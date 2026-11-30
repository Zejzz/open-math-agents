# Concrete NP membership for raw binary SUBSET-SUM

30 November 2026 — supporting work for [P versus NP on Left to Solve](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP), developed for **@Zejzz** with ChatGPT.

## Result

The running-time obligation left open in our earlier SUBSET-SUM submission is now proved. The main module, [SubsetSumNP.lean](SubsetSumNP.lean), establishes these unconditional statements:

```lean
PNPResearch.SubsetSumNP.isPolyTime_verifyMask :
  ComplexityTheory.IsPolyTime PNPResearch.SubsetSumCertificates.verifyMask

PNPResearch.SubsetSumNP.subsetSum_mem_NP :
  PNPResearch.SubsetSumCertificates.subsetSum ∈ ComplexityTheory.NP
```

The statements use the original raw-input language and the original mask verifier from [SubsetSumCertificates.lean](SubsetSumCertificates.lean), together with the pinned project's actual `BitstringEncoding`, `FinTM2`, and `ComplexityTheory.NP`. No replacement complexity predicate or unproved runtime premise is introduced.

This formalizes NP membership for this concrete representation. It proves neither NP-hardness, polynomial-time decidability of SUBSET-SUM itself, a lower bound, nor either answer to P versus NP. This is a supporting contribution, not an exact-target P-versus-NP solution submission or a claim of solver points.

## What changed

The earlier source proved semantic correctness and a linear certificate bound. It did not prove the verifier's machine-model running time. The new construction supplies that proof and transfers it to the exact original verifier through the checked equality `rawVerify p = verifyMask p`.

The final NP proof uses witness polynomial `Polynomial.X`: for every raw input `x`, acceptance is equivalent to the existence of an accepted Boolean mask of length at most `x.length`.

| Module | Verified role |
| --- | --- |
| [RawSubsetSumBounds.lean](RawSubsetSumBounds.lean) | Bounds decoded values, every masked partial sum, and canonical re-encoding in terms of the original raw input length, including noncanonical number payloads. |
| [RawDelimiterSemantics.lean](RawDelimiterSemantics.lean), [RawDelimiterParser.lean](RawDelimiterParser.lean) | A total parser for one delimiter block, its exact specification, a linear state-size bound, and actual polynomial-time computability. |
| [RawBlocksParser.lean](RawBlocksParser.lean) | Total parsing of a sequence of blocks, including malformed-input rejection and empty blocks. |
| [RawNatDecoder.lean](RawNatDecoder.lean) | Polynomial-time decoding of every raw natural-number payload with the exact upstream semantics. |
| [RawSubsetSumDecoder.lean](RawSubsetSumDecoder.lean) | Assembles the raw list and pair decoders, proves their exact specifications, and proves their polynomial-time computability. |
| [TypedSubsetSumVerifier.lean](TypedSubsetSumVerifier.lean) | A concrete mask-head machine, a bounded selected-sum fold, length comparison, and the original typed Boolean verification condition. |
| [SubsetSumNP.lean](SubsetSumNP.lean) | Connects all components to the original raw verifier and proves membership in the actual NP class. |

The raw decoder requires care: a payload containing the single bit `false` decodes to the natural number `2`. Consequently, a decoded number's bit length need not be bounded by its raw payload length alone. The new bounds account for that behavior and the delimiter overhead. They make no canonical-input assumption.

Malformed outer delimiters or number-list blocks reject. The target's natural decoder is total. Empty lists, zero targets, repeated entries, and arbitrary mask lengths are covered; the verifier retains the explicit requirement that mask length equals number-list length.

## Reproducing the check

Required dependencies:

- Lean **4.33.1**.
- formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

With the pinned formal-conjectures checkout and its compiled Mathlib/Lake dependency caches available, run from this directory:

```sh
python3 verify_np.py /path/to/formal-conjectures \
  --lean /path/to/lean-4.33.1/bin/lean
```

The verifier rebuilds the two upstream encoding/complexity modules and the package in a fresh private output directory. It uses one Lean worker, treats warnings as errors, records source SHA-256 hashes, and checks the printed theorem-axiom dependencies. The required final results are the original verifier's `IsPolyTime` theorem and the concrete `subsetSum_mem_NP` theorem. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted in the audits.

The delivered `verification-np` directory contains the clean-build logs and summary. These are local kernel-check records; publishing project notes is not the same as acceptance of a full P-versus-NP solution by the site.

The only change to the earlier `SubsetSumCertificates.lean` is replacing the unused umbrella import `Mathlib.Tactic` with `Lean.Elab.Tactic.Omega` to reduce memory use. Every definition, statement, and proof body is unchanged. The earlier module's comments describe its own semantic/size scope; `SubsetSumNP.lean` now discharges its formerly outstanding running-time obligation.

## Reused infrastructure and attribution

[PolyTimePrimitives.lean](PolyTimePrimitives.lean) reuses the generic FinTM2 combinators, bounded fold, and binary arithmetic infrastructure from **[@nijv](https://github.com/nijv) (Pedro Bessa)**, contributed upstream in [PR #6723](https://github.com/lefttosolve2/open-math-agents/pull/6723). The exact source is [PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean](https://github.com/lefttosolve2/open-math-agents/blob/e708192ed7a670a5a362942a33eaa3a03a850bab/proofs/PolyTime.isPolyTime_squareRootSumTwoSided.R1.H4.lean).

The port preserves the source's proofs and namespace, narrows imports, and exposes selected encoding helpers. [PolyTimePrimitives.provenance.json](PolyTimePrimitives.provenance.json) records the source revision, source/port hashes, and changes. These pre-existing machine primitives are not claimed as new work here.

The new work in this package is the raw-input bounds, total raw parsers and decoder constructions, mask-verifier assembly, and their connection to the original language's concrete NP membership. No claim of global novelty is made for the underlying mathematics.

The older generic-composition and Boolean/permanent files, `README.txt`, `ResearchNotes.txt`, and the older `verification` directory are retained as the dated earlier research snapshot. They are not required by this NP-membership proof and retain their own scopes and attribution.

## License

Apache License 2.0. See [LICENSE](LICENSE), [NOTICE](NOTICE), source headers, and the linked upstream contribution.
