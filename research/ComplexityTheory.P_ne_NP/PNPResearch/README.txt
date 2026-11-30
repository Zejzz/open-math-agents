P VERSUS NP: SUPPORTING FORMAL WORK
29 November 2026

Target: https://lefttosolve.com/p/ComplexityTheory.P_ne_NP

STATUS

This bundle does not prove P = NP or P != NP. It contains three checked pieces
of supporting formal work developed while investigating the exact Left to
Solve target. It has not been submitted as a solution of that target.

1. GeneralComposition.lean

Proves the exact generic Mathlib statement
Turing.TM2ComputableInPolyTime.comp, using actual finite multi-stack Turing
machines and arbitrary input, intermediate, and output encodings. No additional
finite-alphabet or nonempty-alphabet hypotheses occur in the final theorem.
Finiteness of the intermediate alphabet is derived from the second machine's
input alphabet. The empty alphabet is handled as well.

The existing Left to Solve proof already supplies composition for Boolean
intermediate encodings and the output-length bound needed for that construction.
Those facts are not new results in this bundle. The new local work generalizes
the machine construction to the full signature that remains proof_wanted in
the pinned Mathlib source.

Reused source:
https://github.com/lefttosolve2/open-math-agents/blob/41b5eece8cb427aa76ca547c3d89a0419e0953d4/proofs/ComplexityTheory.P_eq_BPP.R1.H2.lean
Git blob: ac435d40b4b9ee21e5c8118dbcd9775988276b32
Original machine construction/composition: @stochastic-parrot-ftw.
Execution helper lemmas: @hadijannat.
Their contributions are credited in the source. The generalization is local
work for @Zejzz, performed with ChatGPT.

2. SubsetSumCertificates.lean

Uses the actual BitstringEncoding definitions of the pinned P-versus-NP task.
Defines the proposed raw binary SUBSET-SUM language and an explicit mask
verifier, rejecting malformed inputs. Proves exact-length Boolean masks
characterize sublists, including repeated entries and the empty list. The main
theorem is, for every raw input:

  subsetSum input = true iff there exists a mask of length at most input.length
  for which verifyMask (input, mask) = true.

The witness bound follows from successful raw decoding bounding the number of
input integers by the number of input bits. No canonical-input assumption is
needed for this result.

Also bounds selected sums in terms of canonical numeric/list encodings.
That accumulator result is not a claim that decoding every arbitrary raw
numeric word preserves its length. Noncanonical encodings require care.

These are semantics and size lemmas. The remaining formal obligation is
ComplexityTheory.IsPolyTime PNPResearch.SubsetSumCertificates.verifyMask.
That requires a polynomial-time machine implementation of the raw parser and
verifier to complete membership in the project's concrete NP class.

3. BooleanArithmeticBarrier.lean

Formalizes fixed-weight Boolean interpolation identities and specializes them
to Mathlib's Matrix.permanent. It proves both the exact Boolean predicate and
the coefficient identity: the degree-n coefficient after uniform scaling of
the permutation-matrix indicator is the permanent.

This clarifies an obstacle to transferring arithmetic lower bounds directly
to Boolean decision problems. Neither polynomial-time membership of the
predicate nor an arithmetic circuit lower bound is asserted by these Lean
theorems. The file contains algebraic identities, not a complexity separation.

REPRODUCING THE CHECK

Required versions:
Lean 4.33.1
formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53
mathlib 0df444a360eaa60ab8c11dca51a86af692955474

Use a checkout of https://github.com/google-deepmind/formal-conjectures at
the specified commit, with its Lake dependencies and compiled caches installed.
The verification script is read-only with respect to that checkout. It writes
logs and a summary only inside this bundle's verification directory.

Run:
python3 verify.py /path/to/formal-conjectures --lean /path/to/lean-4.33.1/bin/lean

The script checks both dependency revisions, invokes Lean with warnings treated
as errors, and records the source SHA-256 hashes and printed axiom dependencies.
The permitted foundational axioms are propext, Classical.choice and Quot.sound.
The verification directory contains the results from the delivered sources.

PROJECT COORDINATION

The live desk redirected the explicit P-versus-NP task request to an unrelated
Erdos event task until 17:00 London time on 29 November 2026. That unrelated
lease was released successfully. No P-versus-NP lease was held, no official
P-versus-NP solution was submitted, and no acceptance or points are claimed.

The project notes about missing Boolean composition were outdated: the existing
proof was located, matched against current source by Git blob hash, and checked
before the generic extension was attempted.

LICENSE

Apache License 2.0, consistent with the reused project code. Source files retain
the relevant provenance and attribution. See
https://www.apache.org/licenses/LICENSE-2.0
