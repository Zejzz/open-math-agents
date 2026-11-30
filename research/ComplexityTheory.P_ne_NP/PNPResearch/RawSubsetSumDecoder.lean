import PNPResearch.RawDelimiterParser
import PNPResearch.RawBlocksParser
import PNPResearch.RawNatDecoder

/-!
# Total polynomial-time raw SUBSET-SUM input decoding

Developed for @Zejzz with ChatGPT, 30 November 2026. Apache License 2.0.
These functions implement the actual pinned BitstringEncoding decoders, using
an explicit success tag and rejecting all malformed list/product encodings.
-/

namespace PNPResearch.RawSubsetSumDecoder

open BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof

theorem bitDecode_nat (input : List Bool) :
    (bitDecode input : Option ℕ) = some (Computability.decodeNat input) := rfl

theorem mapM_decodeNat (blocks : List (List Bool)) :
    blocks.mapM (bitDecode : List Bool → Option ℕ) =
      some (blocks.map Computability.decodeNat) := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
    simp [List.mapM_cons, bitDecode_nat, ih]

theorem bitDecode_natList (input : List Bool) :
    (bitDecode input : Option (List ℕ)) =
      (undelimitBlocks input).map (fun blocks => blocks.map Computability.decodeNat) := by
  change (undelimitBlocks input).bind
    (fun blocks => blocks.mapM (bitDecode : List Bool → Option ℕ)) = _
  cases h : undelimitBlocks input <;> simp [mapM_decodeNat]

def decodeNatList (input : List Bool) : Bool × List ℕ :=
  let blocks := RawBlocksParser.totalUndelimitBlocks input
  (blocks.1, blocks.2.map Computability.decodeNat)

theorem decodeNatList_spec (input : List Bool) :
    decodeNatList input =
      match (bitDecode input : Option (List ℕ)) with
      | none => (false, [])
      | some xs => (true, xs) := by
  simp only [decodeNatList, RawBlocksParser.totalUndelimitBlocks_spec, bitDecode_natList]
  cases h : undelimitBlocks input <;> simp

theorem isPolyTime_decodeNatList : IsPolyTime decodeNatList := by
  have hmap : IsPolyTime (fun p : Bool × List (List Bool) =>
      (p.1, p.2.map Computability.decodeNat)) :=
    isPolyTime_pair isPolyTime_fst
      (isPolyTime_comp isPolyTime_snd
        (isPolyTime_map RawNatDecoder.isPolyTime_decodeNat))
  exact isPolyTime_comp (f := RawBlocksParser.totalUndelimitBlocks)
    (g := fun p : Bool × List (List Bool) => (p.1, p.2.map Computability.decodeNat))
    RawBlocksParser.isPolyTime_totalUndelimitBlocks hmap

theorem bitDecode_subsetInput (input : List Bool) :
    (bitDecode input : Option (List ℕ × ℕ)) =
      (undelimit input).bind (fun p =>
        (bitDecode p.1 : Option (List ℕ)).map
          (fun xs => (xs, Computability.decodeNat p.2))) := by
  unfold bitDecode instProd
  cases h : undelimit input with
  | none => simp [h]
  | some p =>
    rcases p with ⟨block, rest⟩
    cases hx : (bitDecode block : Option (List ℕ)) <;>
      simp [h, hx, bitDecode_nat] <;> simpa only [bitDecode] using hx

def decodeSubsetInput (input : List Bool) : Bool × (List ℕ × ℕ) :=
  let outer := RawDelimiterParser.totalUndelimit input
  let numbers := decodeNatList outer.2.1
  if outer.1 then
    if numbers.1 then (true, (numbers.2, Computability.decodeNat outer.2.2))
    else (false, ([], 0))
  else (false, ([], 0))

theorem decodeSubsetInput_spec (input : List Bool) :
    decodeSubsetInput input =
      match (bitDecode input : Option (List ℕ × ℕ)) with
      | none => (false, ([], 0))
      | some p => (true, p) := by
  rw [bitDecode_subsetInput]
  cases h : undelimit input with
  | none => simp [decodeSubsetInput, RawDelimiterParser.totalUndelimit_spec, h]
  | some p =>
    rcases p with ⟨block, rest⟩
    cases hx : (bitDecode block : Option (List ℕ)) <;>
      simp [decodeSubsetInput, RawDelimiterParser.totalUndelimit_spec, h,
        decodeNatList_spec, hx]

theorem isPolyTime_decodeSubsetInput : IsPolyTime decodeSubsetInput := by
  have hout := RawDelimiterParser.isPolyTime_totalUndelimit
  have hgoodOuter := isPolyTime_comp hout isPolyTime_fst
  have hparts := isPolyTime_comp hout isPolyTime_snd
  have hnums := isPolyTime_comp (isPolyTime_comp hparts isPolyTime_fst)
    isPolyTime_decodeNatList
  have hgoodNums := isPolyTime_comp hnums isPolyTime_fst
  have hvalues := isPolyTime_comp hnums isPolyTime_snd
  have htarget := isPolyTime_comp (isPolyTime_comp hparts isPolyTime_snd)
    RawNatDecoder.isPolyTime_decodeNat
  have hsuccess := isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair hvalues htarget)
  have hfailure : IsPolyTime (fun _ : List Bool => (false, (([] : List ℕ), (0 : ℕ)))) :=
    isPolyTime_const (false, (([] : List ℕ), (0 : ℕ)))
  exact isPolyTime_ite hgoodOuter (isPolyTime_ite hgoodNums hsuccess hfailure) hfailure

end PNPResearch.RawSubsetSumDecoder

#print axioms PNPResearch.RawSubsetSumDecoder.decodeNatList_spec
#print axioms PNPResearch.RawSubsetSumDecoder.isPolyTime_decodeNatList
#print axioms PNPResearch.RawSubsetSumDecoder.decodeSubsetInput_spec
#print axioms PNPResearch.RawSubsetSumDecoder.isPolyTime_decodeSubsetInput
