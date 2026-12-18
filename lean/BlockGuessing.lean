import Std

/-! Exact calculations for Finite-Block Min-Entropy under Time Reversal.
    All probabilities are represented by integer numerators. -/
namespace Guess

/-- Entries in binary order, from 000 to 111. -/
structure V where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  deriving DecidableEq

def scale (s : Nat) (x : V) : V :=
  ⟨s*x.a, s*x.b, s*x.c, s*x.d, s*x.e, s*x.f, s*x.g, s*x.h⟩

def total (x : V) := x.a+x.b+x.c+x.d+x.e+x.f+x.g+x.h

/-- Equation (6). The second row of four entries has oldest bit one. -/
def step (rev : Bool) (x : V) : V :=
  let b := if rev then 24 else 3
  let c := if rev then 3 else 24
  ⟨max (31*x.a) (20*x.b), max (b*x.c) ((51-b)*x.d),
   max (c*x.e) ((51-c)*x.f), max (13*x.g) (38*x.h),
   max (31*x.b) (20*x.a), max (b*x.d) ((51-b)*x.c),
   max (c*x.f) ((51-c)*x.e), max (13*x.h) (38*x.g)⟩

def v (rev : Bool) : Nat → V
  | 0 => ⟨1,1,1,1,1,1,1,1⟩
  | n+1 => step rev (v rev n)

def sum (rev : Bool) (n : Nat) := total (v rev n)
def base (n : Nat) := 8 * 36^n

/-- The group maxima in Section 3.1, in context order. -/
theorem pairs :
    v false 2 = ⟨961,1824,1296,1444,1488,1296,1152,1026⟩ ∧
    v true 2 = ⟨961,1152,1296,1444,837,1296,1488,1824⟩ ∧
    sum false 2 = 10487 ∧ base 2 = 10368 ∧ sum true 2 = 10298 := by
  decide +kernel

/-- lem:integer. Cross multiplication keeps all comparisons exact. -/
theorem certificate :
    v false 22 = scale (36^2) (v false 20) ∧
    v true 36 = scale (36^2) (v true 34) ∧
    (∀ i : Fin 20, 153876607 * base (i.val+2) ≤ 153055008 * sum false (i.val+2)) ∧
    (∀ i : Fin 34, 5184 * sum true (i.val+2) ≤ 5149 * base (i.val+2)) ∧
    153876607 * base 21 = 153055008 * sum false 21 ∧
    5184 * sum true 2 = 5149 * base 2 ∧
    201 * 153055008 < 200 * 153876607 ∧ 200 * 5149 < 199 * 5184 := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 4000000 in
      decide +kernel

theorem distribute (s a b : Nat) : max (s*a) (s*b) = s * max a b := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left s h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left s h)]

theorem homogeneous (r : Bool) (s : Nat) (x : V) :
    step r (scale s x) = scale s (step r x) := by
  have move (a b u w : Nat) : max (a*(s*u)) (b*(s*w)) = s * max (a*u) (b*w) := by
    rw [Nat.mul_left_comm a s, Nat.mul_left_comm b s, distribute]
  simp only [step, scale, move]

theorem totalScale (s : Nat) (x : V) : total (scale s x) = s * total x := by
  simp only [total, scale, Nat.mul_add]

/-- From a single return, all subsequent vectors have the same two-step scaling. -/
theorem propagate (r : Bool) (t : Nat) (h : v r (t+2) = scale (36^2) (v r t))
    (n : Nat) (hn : t ≤ n) : v r (n+2) = scale (36^2) (v r n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => exact h
  | succ m ih =>
    change step r (v r (t+m+2)) = scale (36^2) (step r (v r (t+m)))
    rw [ih, homogeneous]

theorem baseStep (n : Nat) : base (n+2) = 36^2 * base n := by
  simp only [base, Nat.pow_add]
  ac_rfl

theorem extend (r : Bool) (t : Nat) (ht : 2 ≤ t) (h : v r (t+2) = scale (36^2) (v r t))
    (P : Nat → Nat → Prop)
    (stable : ∀ a b, P a b → P (1296*a) (1296*b))
    (init : ∀ n, 2 ≤ n → n < t+2 → P (sum r n) (base n))
    (n : Nat) (hn : 2 ≤ n) : P (sum r n) (base n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < t+2
    · exact init n hn small
    · have hp := congrArg total (propagate r t h (n-2) (by omega))
      have bs := baseStep (n-2)
      rw [Nat.sub_add_cancel hn, totalScale] at hp
      rw [Nat.sub_add_cancel hn] at bs
      unfold sum
      rw [hp, bs]
      exact stable _ _ (ih (n-2) (by omega) (by omega))

/-- Both strict bounds from Lemma 2 hold at every length from two onward. -/
theorem allLengths (n : Nat) (hn : 2 ≤ n) :
    201 * base n < 200 * sum false n ∧ 200 * sum true n < 199 * base n := by
  constructor
  · refine extend false 20 (by decide) certificate.1 (fun a b => 201*b < 200*a) (by intros; omega) ?_ n hn
    intro m hm ht
    have bound := certificate.2.2.1 ⟨m-2, by omega⟩
    simp only [Nat.sub_add_cancel hm] at bound
    have pos : 0 < base m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega
  · refine extend true 34 (by decide) certificate.2.1 (fun a b => 200*a < 199*b) (by intros; omega) ?_ n hn
    intro m hm ht
    have bound := certificate.2.2.2.1 ⟨m-2, by omega⟩
    simp only [Nat.sub_add_cancel hm] at bound
    have pos : 0 < base m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega

/-- All path masses are positive, in particular on the all-zero path. -/
theorem positive (r : Bool) (n : Nat) : 0 < sum r n := by
  have ha : 0 < (v r n).a := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      change 0 < max (31*(v r n).a) (20*(v r n).b)
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) ih) (Nat.le_max_left _ _)
  unfold sum total
  omega

/-- Numerators for k copies, s of which contribute one additional bit. -/
def rounds (f : Nat → Nat) (k j s : Nat) := (f j)^(k-s) * (f (j+1))^s

theorem interpolate (f g : Nat → Nat) (k j s : Nat) (hs : s < k)
    (same : ∀ i, i ≤ 1 → f i = g i)
    (better : ∀ i, 2 ≤ i → f i < g i)
    (pos : ∀ i, 0 < f i) :
    (j*k+s ≤ k → rounds f k j s = rounds g k j s) ∧
    (k < j*k+s → rounds f k j s < rounds g k j s) := by
  unfold rounds
  match j with
  | 0 =>
    simp [same 0 (by decide), same 1 (by decide), Nat.not_lt_of_ge (Nat.le_of_lt hs)]
  | 1 =>
    simp only [Nat.one_mul, same 1 (by decide)]
    constructor
    · intro h
      have : s = 0 := by omega
      simp [this]
    · intro h
      have pg : 0 < g 1 := by rw [← same 1 (by decide)]; exact pos _
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (better 2 (by decide))
        (by omega)) (Nat.pow_pos pg)
  | j+2 =>
    rw [Nat.add_mul]
    constructor
    · intro h
      omega
    · intro _
      have h₁ := Nat.pow_lt_pow_left (better (j+2) (by omega)) (show k-s ≠ 0 by omega)
      have h₂ := Nat.pow_le_pow_left (Nat.le_of_lt (better (j+2+1) (by omega))) s
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos (pos _)))
        (Nat.mul_le_mul_left _ h₂)

/-- eq:flat and eq:split, for the explicit kernel after the product reduction. -/
theorem cutoff (k j s : Nat) (hs : s < k) :
    (j*k+s ≤ k → rounds (sum false) k j s = rounds base k j s ∧
                   rounds base k j s = rounds (sum true) k j s) ∧
    (k < j*k+s → rounds (sum true) k j s < rounds base k j s ∧
                   rounds base k j s < rounds (sum false) k j s) := by
  have forward := interpolate base (sum false) k j s hs
    (by intro i h; match i with
        | 0 => decide
        | 1 => decide
        | _+2 => omega)
    (by intro i h; have := (allLengths i h).1; omega)
    (fun _ => Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have backward := interpolate (sum true) base k j s hs
    (by intro i h; match i with
        | 0 => decide
        | 1 => decide
        | _+2 => omega)
    (by intro i h; have := (allLengths i h).2; omega)
    (positive true)
  exact ⟨fun h => ⟨(forward.1 h).symm, (backward.1 h).symm⟩,
         fun h => ⟨backward.2 h, forward.2 h⟩⟩
end Guess

namespace Guess

/- Rows of a finite table are indexed by observations. The columns in each
   row contain joint word masses multiplied by a common denominator. -/
def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

def score (rows : List (List Nat)) := (rows.map peak).sum

def cross {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (f x)

theorem peakAppend (xs ys : List Nat) :
    peak (xs ++ ys) = max (peak xs) (peak ys) := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp only [List.cons_append, peak, ih, Nat.max_assoc]

theorem peakScale (s : Nat) (xs : List Nat) :
    peak (xs.map (s * ·)) = s * peak xs := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih => simp only [List.map_cons, peak, ih, distribute]

theorem peakProduct (xs ys : List Nat) :
    peak (cross (· * ·) xs ys) = peak xs * peak ys := by
  induction xs with
  | nil => simp [cross, peak]
  | cons x xs ih =>
    change peak ((ys.map (x * ·)) ++ cross (· * ·) xs ys) = max x (peak xs) * peak ys
    rw [peakAppend, peakScale, ih, Nat.mul_comm x, Nat.mul_comm (peak xs),
        distribute, Nat.mul_comm]

/-- Distribute a nonnegative multiplicative weight over a Cartesian product. -/
theorem sumCross {α : Type} (f : α → α → α) (w : α → Nat)
    (h : ∀ a b, w (f a b) = w a * w b) (xs ys : List α) :
    ((cross f xs ys).map w).sum = (xs.map w).sum * (ys.map w).sum := by
  have row (x : α) (zs : List α) :
      ((zs.map (f x)).map w).sum = w x * (zs.map w).sum := by
    induction zs with
    | nil => simp
    | cons z zs ih => simp only [List.map_cons, List.sum_cons, h, ih, Nat.mul_add]
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change (((ys.map (f x)) ++ cross f xs ys).map w).sum = _
    rw [List.map_append, List.sum_append, row, ih, List.map_cons, List.sum_cons, Nat.add_mul]

def joint := cross (cross (fun a b : Nat => a*b))

/-- The averaged row maximum of a product of two finite joint laws. -/
theorem independent (xs ys : List (List Nat)) :
    score (joint xs ys) = score xs * score ys :=
  sumCross _ peak peakProduct xs ys

def repeatTable (xs : List (List Nat)) : Nat → List (List Nat)
  | 0 => [[1]]
  | k+1 => joint (repeatTable xs k) xs

theorem repeated (xs : List (List Nat)) (k : Nat) :
    score (repeatTable xs k) = score xs ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatTable, independent, ih, Nat.pow_succ]

/-- eq:product, for the two groups of independent finite tables,
    before division by the product of their common denominators. -/
theorem interleave (xs ys : List (List Nat)) (k s : Nat) :
    score (joint (repeatTable xs (k-s)) (repeatTable ys s)) =
      score xs ^ (k-s) * score ys ^ s := by
  rw [independent, repeated, repeated]

end Guess

namespace Parity

/-- Numerator of P(d | abc) with denominator 51. Bits in chronological order. -/
def weight (a b c d : Nat) : Nat :=
  let copy := if b = 0 then (if c = 0 then 31 else 3) else (if c = 0 then 24 else 13)
  if a = d then copy else 51-copy

/-- Five-bit joint numerator with denominator 8 * 51^2. The observed
    triple is coded by s. In the reverse experiment the target comes first. -/
def mass (rev : Bool) (s i : Nat) : Nat :=
  let a := s / 4
  let b := s / 2 % 2
  let c := s % 2
  let x := i / 2
  let y := i % 2
  if rev then weight x y a b * weight y a b c
  else weight a b c x * weight b c x y

def signed (rev : Bool) (mask s : Nat) : Int :=
  ((List.range 4).map fun i =>
    let p : Int := mass rev s i
    if (mask / 2 * (i / 2) + mask % 2 * (i % 2)) % 2 = 0 then p else -p).sum

def byMask (rev : Bool) (a : Nat) := (List.range 8).map (signed rev a)
def absolute (xs : List Int) := (xs.map Int.natAbs).sum
def table (rev : Bool) := (List.range 4).map fun a => absolute (byMask rev a)
def entries (rev : Bool) := (List.range 4).flatMap (byMask rev)

/-- The four mean absolute biases in each direction, multiplied by 20808. -/
theorem biases : table false = [20808,6324,8568,8094] ∧
                  table true = [20808,8568,8178,4198] := by
  decide +kernel

/-- Signed masses for all tuples of independent masks and triples. -/
def products (xs : List Int) : Nat → List Int
  | 0 => [1]
  | k+1 => Guess.cross (· * ·) (products xs k) xs

theorem factor (xs : List Int) (k : Nat) :
    absolute (products xs k) = absolute xs ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step := Guess.sumCross (· * ·) Int.natAbs Int.natAbs_mul (products xs k) xs
    change absolute (products xs (k+1)) = absolute (products xs k) * absolute xs at step
    rw [step, ih, Nat.pow_succ]

/-- eq:hash, one-bit absolute parity sum after the independence reduction.
    Divide the sums by 2 * (4 * 20808)^k to get the two TV distances. -/
theorem powers (k : Nat) :
    absolute (products (entries false) k) * 4624^k = 2433^k * (4*20808)^k ∧
    absolute (products (entries true) k) * 612^k = 307^k * (4*20808)^k := by
  rw [factor, factor, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
  constructor <;> apply congrArg (fun x : Nat => x^k) <;> decide +kernel

/-- The two exact comparisons with 2^(-64) in Section 7. -/
theorem threshold :
    2^64 * 307^64 < 2 * 612^64 ∧ 2 * 4624^64 < 2^64 * 2433^64 := by
  decide +kernel

end Parity

namespace History

/-- At v = 11/20 the repeat numerators from E and F are 11 and 18.
    Both components are multiplied by 20^n. -/
def nextPair (x : Nat × Nat) : Nat × Nat :=
  (max (11*x.1) (9*x.2), max (18*x.1) (2*x.2))

def best : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => nextPair (best n)

/-- Scores below have common denominator 3 * 20^n. -/
def one : Nat → Nat
  | 0 => 3
  | n+1 => max (40*(best n).1) (20*(best n).2)

def two (n : Nat) := 2*(best n).1 + (best n).2

def times (t : Nat) (x : Nat × Nat) : Nat × Nat := (t*x.1, t*x.2)

theorem linear (n : Nat) (t : Nat) (x : Nat × Nat)
    (h : best n = times t x) : best (n+1) = times t (nextPair x) := by
  have move (a b u w : Nat) : max (a*(t*u)) (b*(t*w)) = t * max (a*u) (b*w) := by
    rw [Nat.mul_left_comm a t, Nat.mul_left_comm b t, Guess.distribute]
  rw [best, h]
  simp only [nextPair, times, move]

theorem vectors (j : Nat) :
    best (2*j+1) = times (162^j) (11,18) ∧
    best (2*j+2) = times (162^j) (162,198) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.mul_succ]
    have odd := linear _ _ _ ih.2
    have even := linear _ _ _ odd
    constructor
    · rw [odd, Nat.pow_succ]
      simp only [times, Nat.mul_assoc]
      rfl
    · rw [even, Nat.pow_succ]
      simp only [times, Nat.mul_assoc]
      rfl

theorem single (j : Nat) :
    one (2*j+1) = 40 * 162^j ∧ one (2*j+2) = 440 * 162^j := by
  constructor
  · cases j with
    | zero => decide
    | succ j =>
      rw [Nat.mul_succ, one, (vectors j).2, Nat.pow_succ]
      simp only [times]
      omega
  · rw [show 2*j+2 = 2*j+1+1 by omega, one, (vectors j).1]
    simp only [times]
    omega

/-- The example after prop:history. Both informed scores are equal at
    every odd length, and at even lengths their ratio is 261 / 220. -/
theorem gain (j : Nat) :
    one 1 = 40 ∧ two 1 = 40 ∧ one 2 = 440 ∧ two 2 = 522 ∧
    one (2*j+1) = two (2*j+1) ∧
    one (2*j+2) = 440 * 162^j ∧ two (2*j+2) = 522 * 162^j ∧
    220 * two (2*j+2) = 261 * one (2*j+2) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, (single j).2, ?_, ?_⟩
  · rw [(single j).1, two, (vectors j).1]
    simp only [times]
    omega
  · rw [two, (vectors j).2]
    simp only [times]
    omega
  · rw [(single j).2, two, (vectors j).2]
    simp only [times]
    omega

end History

namespace Rates

/-- Vertex weights in binary order as in Appendix A. -/
def z : List Int := [27,47,33,35,41,44,31,33]

/-- Signed subtraction is essential here. A truncated natural difference
    could turn a violation into an apparent equality. -/
def slack (d u : Nat) : Int :=
  let v := 2*(u%4)+d
  let w : Int := Parity.weight (u/4) (u/2%2) (u%2) d
  36*z[u]! - w*z[v]!

/-- eq:potential at the explicit kernel, before perturbation. -/
theorem edges :
    (List.range 8).map (slack 0) = [135,1593,204,857,936,0,9,10] ∧
    (List.range 8).map (slack 1) = [32,12,0,6,19,1479,60,759] := by
  decide +kernel

end Rates

namespace Words

/-- All words in reading order. In the reverse direction both the triple and
    the target are read from right to left. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

/-- Always evaluate the transition on the *chronological* four bits. -/
def edge (rev a b c d : Bool) :=
  if rev then Parity.weight d.toNat c.toNat b.toNat a.toNat
  else Parity.weight a.toNat b.toNat c.toNat d.toNat

/-- Product of transition numerators for a particular target word.
    Divide by 51^n conditionally, or by 8 * 51^n for the joint mass. -/
def mass (rev a b c : Bool) : List Bool → Nat
  | [] => 1
  | d :: rest => edge rev a b c d * mass rev b c d rest

def row (rev a b c : Bool) (n : Nat) := (words n).map (mass rev a b c)

def atTriple (x : Guess.V) (a b c : Bool) : Nat :=
  match a, b, c with
  | false, false, false => x.a
  | false, false, true  => x.b
  | false, true, false  => x.c
  | false, true, true   => x.d
  | true, false, false  => x.e
  | true, false, true   => x.f
  | true, true, false   => x.g
  | true, true, true    => x.h

theorem splitRow (r a b c : Bool) (n : Nat) :
    row r a b c (n+1) =
      (row r b c false n).map (edge r a b c false * ·) ++
      (row r b c true n).map (edge r a b c true * ·) := by
  simp only [row, words, List.map_append, List.map_map, Function.comp_def, mass]

theorem scaledSum (s : Nat) (xs : List Nat) :
    (xs.map (s * ·)).sum = s * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

theorem normalized (r a b c : Bool) (n : Nat) :
    (row r a b c n).sum = 51^n := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    have h : edge r a b c false + edge r a b c true = 51 := by
      cases r <;> cases a <;> cases b <;> cases c <;> decide
    rw [splitRow, List.sum_append, scaledSum, scaledSum, ih, ih, ← Nat.add_mul, h,
        Nat.pow_succ, Nat.mul_comm]

theorem peakRow (r a b c : Bool) (n : Nat) :
    Guess.peak (row r a b c n) = atTriple (Guess.v r n) a b c := by
  induction n generalizing a b c with
  | zero => cases a <;> cases b <;> cases c <;> rfl
  | succ n ih =>
    rw [splitRow, Guess.peakAppend, Guess.peakScale, Guess.peakScale, ih, ih, Guess.v]
    cases r <;> cases a <;> cases b <;> cases c <;> first | rfl | exact Nat.max_comm _ _

def rows (r : Bool) (n : Nat) :=
  (words 3).map fun bits =>
    row r (bits[0]!) (bits[1]!) (bits[2]!) n

/-- eq:integer. All eight conditional rows normalize. The stationary
    sum of maxima is obtained directly from the word products. -/
theorem guessing (r : Bool) (n : Nat) :
    (∀ a b c, (row r a b c n).sum = 51^n) ∧
    Guess.score (rows r n) = Guess.sum r n := by
  refine ⟨fun a b c => normalized r a b c n, ?_⟩
  let f := fun a b c => row r a b c n
  change Guess.score [f false false false, f false false true, f false true false,
    f false true true, f true false false, f true false true, f true true false,
    f true true true] = _
  simp only [f, Guess.score, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, peakRow, atTriple, Guess.sum, Guess.total, Nat.add_assoc]

end Words

namespace Extract

/-- Pairwise minima before the estimate by geometric means. -/
def overlaps : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.map (min x)).sum + overlaps xs

theorem cover (x : Nat) (xs : List Nat) :
    min x (Guess.peak xs) ≤ (xs.map (min x)).sum := by
  induction xs with
  | nil => simp [Guess.peak]
  | cons y ys ih =>
    simp only [Guess.peak, List.map_cons, List.sum_cons]
    omega

/-- The pointwise bound on a list of biases cleared of a common denominator. -/
theorem maximum (xs : List Nat) : xs.sum ≤ Guess.peak xs + overlaps xs := by
  induction xs with
  | nil => simp [Guess.peak, overlaps]
  | cons x xs ih =>
    have h := cover x xs
    rw [List.sum_cons, Guess.peak, overlaps]
    omega

/-- Outward square-root rounding, in thousandths. -/
def x (r : Bool) (s a : Nat) := (Parity.signed r a s).natAbs
def up (r : Bool) (s a : Nat) := Nat.sqrt (10^6 * x r s a) + 1
def squareSum (r : Bool) :=
  ((List.range 8).map fun s => (((List.range 4).map (up r s)).sum)^2).sum

/-- eq:round. Each rounded root strictly dominates the true root.
    Compare the sum of the eight squares to the rational ceilings for d. -/
theorem rounding :
    (∀ r : Bool, ∀ s : Fin 8, ∀ a : Fin 4,
      10^6 * x r s.val a.val < (up r s.val a.val)^2) ∧
    1000 * squareSum false < 464 * (8*16*2601*10^6) ∧
    1000 * squareSum true < 426 * (8*16*2601*10^6) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 4000000 in
      decide +kernel

/-- With b = p/q and d bounded by c/1000, the upper bound at l is
    below 19/20 of 2^(-h) and the lower bound at l+1 exceeds 21/20 of it.
    Rank failure costs at most 1/32 of that tolerance at both lengths.
    Move the correction to the right before clearing denominators. -/
def tests (p q c k h l : Nat) : Bool :=
  let t := 2^l-1
  let u := 2^(l+1)-1
  decide (h+l+1+5 ≤ 2*k) &&
    decide (20*2^h*t*p^k < 19*2*q^k) &&
    decide (21*2*q^k*1000^k + 20*2^h*(u*(u-1)/2)*c^k*q^k < 20*2^h*u*p^k*1000^k)

/-- tab:lengths. Both tolerances with slack for full row rank. -/
theorem cutoffs :
    tests 2433 4624 464 80 64 11 = true ∧ tests 307 612 426 80 64 16 = true ∧
    tests 2433 4624 464 160 128 21 = true ∧ tests 307 612 426 160 128 32 = true := by
  decide +kernel

/-- Integer comparisons equivalent to 0 < -log₂ b - 4/5 < log₂(b / (c/1000)). -/
def rangeTest (p q c : Nat) : Bool :=
  decide (16*p^5 < q^5) && decide (c^5*q^10 < 16*p^10*1000^5)

theorem rates : rangeTest 2433 4624 464 = true ∧ rangeTest 307 612 426 = true := by
  decide +kernel

end Extract

namespace Gap

/-- For a = u/(2v), compare the two candidate products in each forward
    class, in units of 1/(2v)^2. The backward choices are independent. -/
theorem products (u v : Nat) (lo : v ≤ u) (hi : u ≤ 2*v) :
    max (u*u) ((2*v-u)*v) + max (u*v) ((2*v-u)*u) + 2*max (v*u) (v*v)
      = u*u + 3*(u*v) ∧
    u*u + u*v + v*u + v*v = (u+v)^2 := by
  have a : 2*v-u ≤ v := by omega
  have b : (2*v-u)*v ≤ u*u := Nat.mul_le_mul (Nat.le_trans a lo) lo
  have c : (2*v-u)*u ≤ u*v := by
    rw [Nat.mul_comm u v]
    exact Nat.mul_le_mul_right u a
  rw [Nat.max_eq_left b, Nat.max_eq_left c, Nat.max_eq_left (Nat.mul_le_mul_left v lo)]
  constructor
  · rw [Nat.mul_comm v u]
    omega
  · rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    ac_rfl

end Gap

namespace Sharp

/-- All entries are best one-step probabilities scaled by 2h, hence in [h,2h].
    E(t,b,c) is the excess for incoming (t,c) and outgoing (t,b).
    Natural subtraction implements the positive part. -/
def excess (h t b c : Nat) :=
  (2*h*max t b - t*(t+b)) + (2*h*max t b - c*(t+b))

def g (h t b c : Nat) := 2*h*b - c*(t+b)

theorem localBounds (h t b c : Nat) (ht : h ≤ t) (th : t ≤ 2*h)
    (hc : h ≤ c) (cb : c ≤ b) :
    excess h t c b + g h t b c ≤ excess h t b c ∧
    excess h t b c ≤ excess h t c b + g h t b c + h*(max t b - min t b) := by
  have hb : h ≤ b := Nat.le_trans hc cb
  have tc := Nat.mul_le_mul_left t (show 2*h ≤ t+c by omega)
  have tb := Nat.mul_le_mul_left t (show 2*h ≤ t+b by omega)
  have ct := Nat.mul_le_mul_left c (show 2*h ≤ t+b by omega)
  have bc := Nat.mul_le_mul_left b (show 2*h ≤ t+c by omega)
  have hl := Nat.mul_le_mul_right (t+b) ht
  have cl := Nat.mul_le_mul_right (t+b) hc
  have bl := Nat.mul_le_mul_right (t+c) hb
  have htc := Nat.mul_le_mul_right (b-c) th
  have ch := Nat.mul_le_mul_right (t+b) cb
  have hu := Nat.mul_le_mul_left h cb
  have hw := Nat.mul_le_mul_left t cb
  have hm := Nat.mul_le_mul_left h ht
  have hv := Nat.mul_le_mul_left h hb
  unfold excess g
  rcases Nat.le_total t b with u | u
  · rw [Nat.max_eq_right u, Nat.min_eq_left u]
    have he := Nat.mul_le_mul_left h u
    rcases Nat.le_total t c with v | v
    · rw [Nat.max_eq_right v]
      simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
      simp only [Nat.mul_comm] at *
      constructor <;> omega
    · rw [Nat.max_eq_left v]
      simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
      simp only [Nat.mul_comm] at *
      constructor <;> omega
  · rw [Nat.max_eq_left u, Nat.max_eq_left (Nat.le_trans cb u), Nat.min_eq_right u]
    have he := Nat.mul_le_mul_left h u
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
    simp only [Nat.mul_comm] at *
    constructor <;> omega


/-- The nonnegative product (2h-x)(2h-y), rearranged. -/
theorem corner (h x y : Nat) (hx : x ≤ 2*h) (hy : y ≤ 2*h) :
    h*x+h*x+(h*y+h*y) ≤ x*y+(h*h+h*h+(h*h+h*h)) := by
  have p := Nat.mul_le_mul_right (2*h-x) hy
  have q := Nat.mul_le_mul_right y hx
  have w := Nat.mul_le_mul_right (2*h) hx
  simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
  simp only [Nat.mul_comm] at *
  omega

def common (a b c d : Nat) := (a+b)*(a+c) + (d+b)*(d+c)

/-- The signed difference of the two excesses is at most 1/9 of
    the common contribution for all rational parameters with b ≥ c. -/
theorem ninth (h a b c d : Nat) (ha : h ≤ a) (ah : a ≤ 2*h)
    (hc : h ≤ c) (cb : c ≤ b) (bh : b ≤ 2*h) (hd : h ≤ d) (dh : d ≤ 2*h) :
    9 * (excess h a b c + excess h d c b) ≤
      common a b c d + 9 * (excess h a c b + excess h d b c) := by
  have hb := Nat.le_trans hc cb
  have ch := Nat.le_trans cb bh
  have u := (localBounds h a b c ha ah hc cb).2
  have v := (localBounds h d b c hd dh hc cb).1
  have w := Nat.mul_le_mul_left h hc
  have j := Nat.mul_le_mul_left h hb
  have k := Nat.mul_le_mul_left h hd
  have l := Nat.mul_le_mul_left h ha
  have x := Nat.mul_le_mul_left h ah
  have y := Nat.mul_le_mul_left h dh
  have z := Nat.mul_le_mul_left h bh
  unfold common
  unfold g at u v
  rcases Nat.le_total a b with s | s
  · rw [Nat.max_eq_right s, Nat.min_eq_left s] at u
    have m := Nat.mul_le_mul (Nat.add_le_add_right ha b) (Nat.add_le_add_right ha c)
    have i := Nat.mul_le_mul_left h s
    have n := Nat.mul_le_mul_left c ha
    have a₁ := corner h b c bh ch
    have a₂ := corner h d b dh bh
    have a₃ := corner h d c dh ch
    have a₄ := corner h d d dh dh
    have a₅ := Nat.mul_le_mul_left c hd
    have a₆ := Nat.mul_le_mul_left c hb
    have a₇ := Nat.mul_le_mul hd hd
    have a₈ := Nat.mul_le_mul hb hd
    have a₉ := Nat.mul_le_mul_right (c-h) dh
    have a₁₀ := Nat.mul_le_mul_left (2*h) hc
    have a₁₁ := Nat.mul_le_mul_left d hc
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
    simp only [Nat.mul_comm] at *
    omega
  · rw [Nat.max_eq_left s, Nat.min_eq_right s] at u
    have m := Nat.mul_le_mul (show h+h ≤ a+b by omega) (show a+h ≤ a+c by omega)
    have n := Nat.mul_le_mul (show h+h ≤ d+b by omega) (show h+h ≤ d+c by omega)
    have p := Nat.mul_le_mul hc (show b+b ≤ a+b by omega)
    have q := Nat.mul_le_mul_left h s
    simp only [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_sub] at *
    simp only [Nat.mul_comm] at *
    omega


/-- Eight times the two-bit optimum, scaled by the square of 2h. -/
def aggregate (h a b c d : Nat) :=
  common a b c d + excess h a b c + excess h d c b

/-- The factor 10/9 after grouping the contexts. Swapping b,c reverses time. -/
theorem ratio (h a b c d : Nat) (ha : h ≤ a) (ah : a ≤ 2*h)
    (hb : h ≤ b) (bh : b ≤ 2*h) (hc : h ≤ c) (ch : c ≤ 2*h)
    (hd : h ≤ d) (dh : d ≤ 2*h) :
    9 * aggregate h a b c d ≤ 10 * aggregate h a c b d := by
  have symmetry : common a c b d = common a b c d := by
    unfold common
    ac_rfl
  unfold aggregate
  rw [symmetry]
  rcases Nat.le_total c b with cb | bc
  · have bound := ninth h a b c d ha ah hc cb bh hd dh
    omega
  · have swapped := ninth h d c b a hd dh hb bc ch ha ah
    have e : common d c b a = common a b c d := by
      unfold common
      ac_rfl
    rw [e] at swapped
    omega

end Sharp
