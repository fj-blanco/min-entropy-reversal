"""Exact checks for Finite-Block Min-Entropy under Time Reversal.

Run with Python 3.10 or later. No third-party packages are needed.
Only the figure coordinates and the printed decimal summaries use floats.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, log2

FORWARD = (31, 3, 24, 13)
BACKWARD = (31, 24, 3, 13)


def continuations(weights, last):
    """Integer optimal probabilities, multiplied by 51**n."""
    vectors = [[1] * 8]
    for _ in range(last):
        previous = vectors[-1]
        current = []
        for context in range(8):
            oldest, suffix = divmod(context, 4)
            copy = weights[suffix]
            successor = 2 * suffix + oldest
            current.append(max(copy * previous[successor],
                               (51 - copy) * previous[successor ^ 1]))
        vectors.append(current)
    return vectors


def check_returns():
    forward = continuations(FORWARD, 36)
    backward = continuations(BACKWARD, 36)
    for vectors, time, sign in [(forward, 20, 1), (backward, 34, -1)]:
        assert sum(vectors[1]) == 8 * 36
        assert vectors[time + 2] == [36**2 * x for x in vectors[time]]
        for n in range(2, time + 2):
            baseline = 8 * 36**n
            assert sign * 200 * (sum(vectors[n]) - baseline) > baseline
    assert sum(forward[2]) == 10487 and sum(backward[2]) == 10298
    for f, b in zip(forward, backward):
        assert max(f) == max(b)
    print("Both vector returns and all strict bounds verified.")
    for label, vectors in [("Forward", forward), ("Backward", backward)]:
        print(label, "figure coordinates at multiples of 64")
        for n in range(1, 11):
            residual = -64 * log2(Fraction(sum(vectors[n]), 8 * 36**n))
            print(f"({n},{residual:.5f})", end=" ")
        print()
    return forward, backward


def check_potential():
    z = (27, 47, 33, 35, 41, 44, 31, 33)
    gaps = [[], []]
    for context in range(8):
        oldest, suffix = divmod(context, 4)
        for bit in (0, 1):
            numerator = FORWARD[suffix] if bit == oldest else 51 - FORWARD[suffix]
            gaps[bit].append(36 * z[context] - numerator * z[2 * suffix + bit])
    assert gaps == [[135, 1593, 204, 857, 936, 0, 9, 10],
                    [32, 12, 0, 6, 19, 1479, 60, 759]]
    print("All 16 edge inequalities verified.")


def check_matrix_powers(forward, backward):
    """Use only the forward word law. Keep both endpoints of each path."""
    states = range(8)
    bits = [tuple(map(int, f"{i:03b}")) for i in states]
    matrix = [[word_weight(u + v[-1:], 1) if u[1:] == v[:2] else 0
               for v in bits] for u in bits]
    assert all(sum(row) == 51 for row in matrix)
    assert all(sum(col) == 51 for col in zip(*matrix))

    def compose(a, b):
        return [[max(a[i][l] * b[l][j] for l in states) for j in states]
                for i in states]

    def power(n):
        if n == 1:
            return matrix
        half = power(n // 2)
        square = compose(half, half)
        return square if n % 2 == 0 else compose(square, matrix)

    # Uniform stationary masses cancel when conditioning on the endpoint.
    # A backward context is indexed in reverse chronological order.
    for n in range(1, 37):
        paths = power(n)
        assert list(map(max, paths)) == forward[n]
        columns = list(map(max, zip(*paths)))
        assert [columns[bits.index(v[::-1])] for v in bits] == backward[n]
    def ratio(vectors, n):
        return Fraction(sum(vectors[n]), 8 * 36**n)

    assert min((ratio(forward, n), n) for n in range(2, 22)) == (
        Fraction(153876607, 153055008), 21)
    assert max((ratio(backward, n), n) for n in range(2, 36)) == (
        Fraction(5149, 5184), 2)
    print("Forward matrix powers verified all 72 vectors and the two extrema.")


def check_extrapolation(forward, backward):
    """Reconstruct Table 1 from the checked vectors at lengths one and two."""
    one = Fraction(sum(forward[1]), 8 * 51)
    guess = [Fraction(sum(v[2]), 8 * 51**2)**64 for v in (forward, backward)]
    extrapolation = one**128
    assert guess[1] < extrapolation < guess[0]
    assert Fraction(3195, 1000) < guess[0] / guess[1] < Fraction(3205, 1000)
    for label, score in zip(("Preceding", "Rate", "Following"),
                            (guess[0], extrapolation, guess[1])):
        print(f"{label}: {-log2(score):.2f} bits, relative success {float(score / extrapolation):.2f}")


def pairs(weights, reverse):
    """Conditional masses of the four pairs for each chronological triple."""
    rows = [[0] * 4 for _ in range(8)]

    def transition(a, b, c, d):
        q = weights[2*b+c]
        return q if a == d else 1-q

    for w in product((0, 1), repeat=5):
        a, b, c = w[2:] if reverse else w[:3]
        i, j = w[:2] if reverse else w[3:]
        rows[4*a+2*b+c][2*i+j] = transition(*w[:4]) * transition(*w[1:])
    assert all(sum(row) == 1 for row in rows)
    return rows


def check_gap():
    half = Fraction(1, 2)
    for a in [Fraction(3, 5), Fraction(3, 4), Fraction(99, 100), Fraction(999, 1000)]:
        weights = [a, half, a, half]
        plus, minus = [sum(map(max, pairs(weights, rev))) / 8 for rev in (False, True)]
        assert plus == (a*a + 3*a/2)/4 and minus == (a + half)**2/4
        assert 1 < plus/minus < Fraction(10, 9)
    print("Both two-bit optima for the larger gap verified at four rational parameters.")


def check_sharpness():
    """Compare the grouped expression with chronological five-bit word counts."""
    D = 8
    words = list(product((0, 1), repeat=5))

    def excess(t, b, c):
        return sum(max(0, D*max(t, b) - x*(t+b)) for x in (t, c))

    def grouped(a, b, c, d):
        return (a+b)*(a+c) + (d+b)*(d+c) + excess(a,b,c) + excess(d,c,b)

    for q in product(range(D+1), repeat=4):
        def edge(a, b, c, d):
            w = q[2*b+c]
            return w if a == d else D-w
        prefix, suffix = Counter(), Counter()
        for w in words:
            p = edge(*w[:4])*edge(*w[1:])
            prefix[w[:3]] = max(prefix[w[:3]], p)
            suffix[w[2:]] = max(suffix[w[2:]], p)
        a,b,c,d = [max(x, D-x) for x in q]
        plus, minus = sum(prefix.values()), sum(suffix.values())
        assert plus == grouped(a,b,c,d) and minus == grouped(a,c,b,d)
        assert 9*max(plus, minus) <= 10*min(plus, minus)
        if all(0 < x < D for x in q):
            assert 9*max(plus, minus) < 10*min(plus, minus)
    print("Both grouped scores and the sharp bound verified on all 6561 grid kernels.")


def moments(reverse):
    """Upper bound d by rounding each of the 32 individual roots upwards."""
    rows = pairs([Fraction(x, 51) for x in FORWARD], reverse)
    assert all((2601*p).denominator == 1 for row in rows for p in row)
    nums = [[abs(sum((-1)**((w & mask).bit_count()) * int(2601*p)
                     for w, p in enumerate(row))) for mask in range(4)] for row in rows]
    b = Fraction(sum(map(sum, nums)), 8*4*2601)
    rounded = sum(sum(1 + isqrt(x*10**6) for x in row)**2 for row in nums)
    ceiling = Fraction(426 if reverse else 464, 1000)
    assert Fraction(rounded, 8*16*2601*10**6) < ceiling
    assert b == (Fraction(307, 612) if reverse else Fraction(2433, 4624))
    # 0 < -log2(b) - 4/5 < log2(b/ceiling)
    assert 16*b**5 < 1 and ceiling**5 < 16*b**10
    return b, ceiling


def bounds(b, ceiling, k, ell):
    t = 2**ell - 1
    return ((t*b**k - (t*(t-1)//2)*ceiling**k)/2, t*b**k/2)


def check_lengths():
    for k, h, lengths in [(80, 64, (11, 16)), (160, 128, (21, 32))]:
        for side, length in enumerate(lengths):
            b, ceiling = moments(side)
            upper = bounds(b, ceiling, k, length)[1] * 2**h
            lower = bounds(b, ceiling, k, length+1)[0] * 2**h
            rank_cost = Fraction(2**(h+length+1), 2**(2*k))
            assert rank_cost < Fraction(1, 32)
            assert upper < Fraction(19, 20) and lower > Fraction(21, 20)
            assert upper + rank_cost < 1 < lower - rank_cost
            if k == 160:
                guessing = Fraction((10487, 10298)[side], 20808)**k
                assert guessing > Fraction(1, 2**(2*h-1))
                print(f"Conditional min-entropy at k=160, side {side}: {-log2(guessing):.2f}")
            print(f"k={k}, {'- ' if side else '+ '}L={length}, "
                  f"upper/epsilon={float(upper):.4f}, lower/epsilon={float(lower):.4f}")


def check_hashes():
    """Compute TV from actual output histograms. No Fourier transform."""
    for k in (1, 2, 3):
        size = 1 << (2*k)
        total = 8**k * 51**(2*k)
        groups = [defaultdict(Counter) for _ in range(2)]
        for word in product((0, 1), repeat=5*k):
            weight = word_weight(word, k)
            for table, s, w in [(groups[0], word[:3*k], word[3*k:]),
                                (groups[1], word[2*k:], word[:2*k])]:
                table[s][int("".join(map(str, w)), 2)] += weight
        for side, rows in enumerate(groups):
            assert all(sum(row.values()) == 51**(2*k) for row in rows.values())
            collision = sum(x*x for row in rows.values() for x in row.values())
            assert Fraction(collision, total * 51**(2*k)) == Fraction(156257, 397953)**k
            bias, ceiling = moments(side)
            for ell in range(1, 3 if k < 3 else 2):
                q = 1 << ell
                deviations = []
                full_rank = []
                for masks in product(range(size), repeat=ell):
                    outputs = [sum(((mask & w).bit_count() % 2) << j
                                   for j, mask in enumerate(masks))
                               for w in range(size)]
                    deviation = 0
                    for row in rows.values():
                        counts = [0] * q
                        for w, x in row.items():
                            counts[outputs[w]] += x
                        deviation += sum(abs(q*x - 51**(2*k)) for x in counts)
                    deviations.append(deviation)
                    if len(set(outputs)) == q:
                        full_rank.append(deviation)
                tv = Fraction(sum(deviations), 2*q*total*len(deviations))
                tv_full = Fraction(sum(full_rank), 2*q*total*len(full_rank))
                failure = 1 - Fraction(len(full_rank), len(deviations))
                assert abs(tv_full - tv) <= failure <= Fraction(q-1, size)
                lower, upper = bounds(bias, ceiling, k, ell)
                assert max(lower, bias**k / 2) <= tv <= upper
                if k == ell == 1:
                    expected = [[20808, 6324, 8568, 8094], [20808, 8568, 8178, 4198]]
                    assert deviations == [2 * b for b in expected[side]]
    plus, minus = [x**64 / 2 for x in (Fraction(2433, 4624), Fraction(307, 612))]
    assert minus < Fraction(1, 2**64) < plus
    assert 15 * minus < plus
    assert Fraction(21235, 1000) < plus / minus < Fraction(21245, 1000)
    print("Hash histograms verified for (k, ell) = (1,1), (1,2), (2,1), (2,2), (3,1).")
    print("Exact formula at k = 64 gives one-bit TV", float(plus), float(minus))


def word_weight(word, k):
    """Mass times 2**(3*k) * 51**(len(word)-3*k) for a complete path."""
    value = 1
    for i in range(3 * k, len(word)):
        suffix = 2 * word[i - 2*k] + word[i - k]
        copy = FORWARD[suffix]
        value *= copy if word[i] == word[i - 3*k] else 51 - copy
    return value


def check_words(forward, backward):
    """Group one word law from the two ends, independently of the recursion."""
    for k in (1, 2, 3):
        p = 3 * k
        for n in range(1, 9):
            prefixes = defaultdict(list)
            suffixes = defaultdict(list)
            for word in product((0, 1), repeat=p + n):
                weight = word_weight(word, k)
                prefixes[word[:p]].append(weight)
                suffixes[word[-p:]].append(weight)
            for groups, vectors in [(prefixes, forward), (suffixes, backward)]:
                assert all(sum(row) == 51**n for row in groups.values())
                rounds, extra = divmod(n, k)
                expected = sum(vectors[rounds]) ** (k - extra)
                expected *= sum(vectors[rounds + 1]) ** extra
                assert sum(map(max, groups.values())) == expected
            if n <= k:
                for m in range(p + 1):
                    left = defaultdict(Counter)
                    right = defaultdict(Counter)
                    for word in product((0, 1), repeat=p + n):
                        weight = word_weight(word, k)
                        left[word[p-m:p]][word[p:]] += weight
                        right[word[n:n+m]][word[:n]] += weight
                    # Contexts of length m are uniform on both sides.
                    def spectra(groups):
                        return sorted(sorted(row.values()) for row in groups.values())

                    assert spectra(left) == spectra(right)
    print("Enumeration verified both directions, k = 1, 2, 3 and n = 1 through 8.")


def check_history():
    """Enumerate the repeat model at v = 11/20 with stationary pair weights."""
    for n in range(1, 11):
        groups = [defaultdict(Counter) for _ in range(3)]
        for word in product((0, 1), repeat=n + 2):
            weight = 2 if word[0] == word[1] else 1  # denominator 6
            for i in range(2, n + 2):
                repeat = 11 if word[i-2] == word[i-1] else 18
                weight *= repeat if word[i] == word[i-1] else 20 - repeat
            for m, table in enumerate(groups):
                table[word[2-m:2]][word[2:]] += weight
        probabilities = [
            Fraction(sum(max(row.values()) for row in table.values()), 6 * 20**n)
            for table in groups
        ]
        hidden, one, two = probabilities
        rate_squared = Fraction(81, 200) ** n
        assert hidden**2 < rate_squared < two**2
        if n % 2:
            assert one == two
        else:
            assert one**2 < rate_squared and two / one == Fraction(261, 220)
    print("All three history lengths verified at n = 1 through 10.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_potential()
    forward, backward = check_returns()
    check_matrix_powers(forward, backward)
    check_extrapolation(forward, backward)
    check_words(forward, backward)
    check_history()
    check_gap()
    check_sharpness()
    check_lengths()
    check_hashes()
