# Finite-Block Min-Entropy under Time Reversal

[Paper (PDF)](main.pdf) · [Standalone LaTeX](main.tex) · [Lean proofs](lean/BlockGuessing.lean) · [Exact checks](verify.py)

For a stationary binary source, guessing a block given the preceding
bits can be easier than guessing it given the following bits. For two-bit
guesses at Markov order three with uniform triples, the sharp ratio of
success probabilities is 10/9.

The paper also gives a uniform 320-bit block for which a public random
linear hash can produce at most 21 bits within distance 2⁻¹²⁸ of uniform
when the preceding 480 bits are public. With the following 480 bits public,
the maximum rises to 32. Both cutoffs hold for full-row-rank matrices as well.

## Building the paper

To build the paper, copy **only `main.tex`** into an empty directory and
run `pdflatex main.tex` three times. The proof links, index and Lean source
are inline. pdfLaTeX writes a versioned auxiliary file for the PDF attachment.

The last page identifies each checked step in `lean/BlockGuessing.lean`.
Click a line number to open the pinned source on GitHub. Click the
declaration to return to the paper. For offline browsing, open
[`generated/BlockGuessing.html`](generated/BlockGuessing.html) locally.

## Reproducing the checks

Use a full clone or a source archive, Python 3.10 or later,
the toolchain in `lean/lean-toolchain` (Lean and Lake
4.36.0), pdfLaTeX with the packages listed in the preamble, Poppler and
MuPDF's `mutool`. The Lean project imports only Std and the scripts use the
Python standard library. From the directory containing this file, run

```sh
python3 scripts/check.py
```

This checks the proof map against the module, runs the exact Python checks,
builds the Lean library, audits the named theorems, typesets the paper,
checks the PDF links and compares the embedded source with the audited file.
The type and axiom report is in [generated/audit.txt](generated/audit.txt).
The module uses only `propext` and `Quot.sound`. The finite certificate
itself needs neither. After Lean checks the proofs, the script replays the
module with `leanchecker-paranoid`, exports all 43 theorems and their
dependencies with `leanexport`, and checks the export with Nanoda 0.4.17.
These binaries are part of the pinned Linux toolchain. The Nanoda
configuration rejects any other axiom.

To run the checks separately, use

```sh
python3 verify.py
python3 scripts/lean_links.py proofs.json
cd lean
lake build
lake env lean ../generated/LinkAudit.lean
```

## Mathematical scope

The integer certificate in Lemma 2 is checked in full. The other links mark
individual steps, and Appendix D identifies the remaining written arguments.
The file uses the following normalizations.

* `Guess` stores the eight continuation maxima in binary order after multiplying
  by 51 to the power of the target length. The backward index lists the
  same triples in reverse chronological order.
  `Guess.cutoff` compares products of sums with the corresponding products of
  the baseline numerators. The common positive denominators cancel.
* `Words` enumerates binary words and multiplies the chronological edge
  weights in each direction. It proves by induction that each row is
  normalized and that its maximum agrees with the recurrence for every length.
* `Gap` checks the maximizing products for the second family with rational
  parameters. Section 6 gives the argument for real parameters and the limit.
* `Sharp` proves the factor 10/9 for the two grouped scores with arbitrary
  rational parameters in the admissible range. Section 6.2 derives these
  scores and proves the real inequality. The optimum for coupled sources
  of higher order remains open.
* `History` multiplies the two informed guessing probabilities by
  three times 20 to the power of the target length. It treats the worked
  example at 11/20.
* `Parity` enumerates the masks and triples using five-bit joint masses with
  denominator 20808. For k copies the absolute sum is divided by twice
  the kth power of 83232. The probabilistic reduction to these products
  and the multiple-output Fourier argument are given in the paper.
* `Extract` proves the pairwise minimum inequality for integer lists,
  verifies all 64 square-root roundings, and checks the rational comparisons
  for the two output lengths in each direction, their margins under
  conditioning on full row rank, and the scaling argument.
  The proofs of the probability bounds and the asymptotic result remain
  in the manuscript.
* `Rates` checks the signed edge differences at the explicit kernel.
  Extending them to nearby parameters uses the continuity argument in Appendix A.

The Python calculations independently check the vectors via endpoints of
paths and the hash distances via direct counts for small blocks. They
verify the output cutoffs using exact fractions at the proposed length
and one bit beyond it. The cutoffs hold both for a uniform binary matrix
and for its distribution conditioned on full row rank. Direct word counts
check the two grouped scores on the grid of 6,561 kernels with transition
probabilities in eighths, including the boundary. The Lean
audit checks the formal statements. The translation between those statements
and the probability model still calls for mathematical review.

## Updating the pointers

The checker verifies the SHA-256 digest in every build. In a Git checkout
it also compares the module with the pinned commit.
Edit the proofs in `lean/BlockGuessing.lean` and the link metadata in
`proofs.json`. The generator updates their copies in `main.tex`.
The checker verifies those copies and compiles `main.tex` in isolation.
After reviewing changes to the Lean code and comparing each theorem type
with its text, set `commit` to `null` in `proofs.json` and run

```sh
python3 scripts/lean_links.py proofs.json --refresh
python3 scripts/check.py
```

For a public edition set `commit` to the full 40-character hash of a public
commit containing the identical module at the recorded repository path.
Regenerate the links without `--refresh` and run the complete checks. Verify
anonymous access to the pinned source lines before distribution.
