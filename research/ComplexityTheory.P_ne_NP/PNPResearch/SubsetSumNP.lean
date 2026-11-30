import PNPResearch.RawSubsetSumDecoder
import PNPResearch.TypedSubsetSumVerifier

/-!
# The raw binary SUBSET-SUM language belongs to the concrete NP class

Developed for @Zejzz with ChatGPT, 30 November 2026. Apache License 2.0.

This closes the running-time obligation left open by SubsetSumCertificates.
It proves membership in the actual pinned `ComplexityTheory.NP`, using the
original raw language and original mask verifier. It proves neither a lower
bound nor NP-hardness, and does not decide P versus NP.
-/

namespace PNPResearch.SubsetSumNP

open BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open PNPResearch.SubsetSumCertificates

def rawVerify (p : List Bool × List Bool) : Bool :=
  let decoded := RawSubsetSumDecoder.decodeSubsetInput p.1
  if decoded.1 then
    TypedSubsetSumVerifier.typedVerifier ((p.2, decoded.2.1), decoded.2.2)
  else false

theorem rawVerify_eq_verifyMask (p : List Bool × List Bool) :
    rawVerify p = verifyMask p := by
  cases h : (bitDecode p.1 : Option (List ℕ × ℕ)) with
  | none =>
    simp [rawVerify, RawSubsetSumDecoder.decodeSubsetInput_spec, h, verifyMask]
  | some q =>
    rcases q with ⟨xs, target⟩
    simp [rawVerify, RawSubsetSumDecoder.decodeSubsetInput_spec, h, verifyMask,
      TypedSubsetSumVerifier.typedVerifier]

theorem isPolyTime_rawVerify : IsPolyTime rawVerify := by
  have hdecoded : IsPolyTime (fun p : List Bool × List Bool =>
      RawSubsetSumDecoder.decodeSubsetInput p.1) :=
    isPolyTime_comp isPolyTime_fst RawSubsetSumDecoder.isPolyTime_decodeSubsetInput
  have hgood := isPolyTime_comp hdecoded isPolyTime_fst
  have hdata := isPolyTime_comp hdecoded isPolyTime_snd
  have hxs := isPolyTime_comp hdata isPolyTime_fst
  have htarget := isPolyTime_comp hdata isPolyTime_snd
  have hmask : IsPolyTime (fun p : List Bool × List Bool => p.2) := isPolyTime_snd
  have htyped := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_pair hmask hxs) htarget)
    TypedSubsetSumVerifier.isPolyTime_typedVerifier
  exact isPolyTime_ite hgood htyped (isPolyTime_const false)

/-- The exact verifier from the previous supporting submission is polynomial time. -/
theorem isPolyTime_verifyMask : IsPolyTime verifyMask := by
  have heq : rawVerify = verifyMask := funext rawVerify_eq_verifyMask
  exact (congrArg (fun f : (List Bool × List Bool) → Bool => IsPolyTime f) heq).mp
    isPolyTime_rawVerify

/-- Membership of our raw binary SUBSET-SUM language in the project's concrete NP. -/
theorem subsetSum_mem_NP : subsetSum ∈ ComplexityTheory.NP := by
  refine ⟨Polynomial.X, verifyMask, isPolyTime_verifyMask, ?_⟩
  intro input
  simpa only [Polynomial.eval_X] using subsetSum_iff_exists_bounded_certificate input

end PNPResearch.SubsetSumNP

#print axioms PNPResearch.SubsetSumNP.rawVerify_eq_verifyMask
#print axioms PNPResearch.SubsetSumNP.isPolyTime_verifyMask
#print axioms PNPResearch.SubsetSumNP.subsetSum_mem_NP
