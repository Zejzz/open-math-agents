import PNPResearch.SubsetSumCertificates

/-!
# Raw encoding bounds for the binary SUBSET-SUM verifier

Bounds below concern the actual `BitstringEncoding` decoder, including successful
noncanonical natural-number encodings. They do not establish a running-time
bound for a Turing machine and do not prove or refute P versus NP.
-/

namespace PNPResearch.RawSubsetSumBounds

open BitstringEncoding
open PNPResearch.SubsetSumCertificates

/-- A positive-number payload can acquire one implicit high bit when decoded. -/
theorem decodePosNum_natSize_le (bits : List Bool) :
    (Computability.decodePosNum bits).natSize ≤ bits.length + 1 := by
  induction bits with
  | nil => simp [Computability.decodePosNum, PosNum.natSize]
  | cons b bits ih =>
    cases b with
    | false =>
      simpa only [Computability.decodePosNum, PosNum.natSize, List.length_cons,
        Nat.succ_le_succ_iff] using ih
    | true =>
      by_cases h : bits = []
      · subst bits
        simp [Computability.decodePosNum, PosNum.natSize]
      · simpa only [Computability.decodePosNum, h, ↓reduceIte, PosNum.natSize,
          List.length_cons, Nat.succ_le_succ_iff] using ih

/-- Arbitrary natural-number payloads decode to at most one extra bit. -/
theorem decodeNat_size_le (bits : List Bool) :
    (Computability.decodeNat bits).size ≤ bits.length + 1 := by
  change Nat.size (Computability.decodeNum bits : ℕ) ≤ _
  rw [← Num.natSize_to_nat]
  by_cases h : bits = []
  · subst bits
    simp [Computability.decodeNum, Num.natSize]
  · simpa [Computability.decodeNum, h, Num.natSize] using
      decodePosNum_natSize_le bits

/-- The empty payload decodes to zero, so twice the payload length always suffices. -/
theorem decodeNat_size_le_twice (bits : List Bool) :
    (Computability.decodeNat bits).size ≤ 2 * bits.length := by
  cases bits with
  | nil => simp [Computability.decodeNat, Computability.decodeNum]
  | cons b bits =>
    have h := decodeNat_size_le (b :: bits)
    simp only [List.length_cons] at *
    omega

/-- Successful raw natural decoding has the same one-bit overhead bound. -/
theorem bitDecode_nat_size_le (bits : List Bool) (n : ℕ)
    (h : bitDecode bits = some n) : n.size ≤ bits.length + 1 := by
  change some (Computability.decodeNat bits) = some n at h
  cases Option.some.inj h
  exact decodeNat_size_le bits

/-- Successful raw natural decoding needs at most twice the payload bit budget. -/
theorem bitDecode_nat_size_le_twice (bits : List Bool) (n : ℕ)
    (h : bitDecode bits = some n) : n.size ≤ 2 * bits.length := by
  change some (Computability.decodeNat bits) = some n at h
  cases Option.some.inj h
  exact decodeNat_size_le_twice bits

/-- A successful block parse accounts for every payload and delimiter bit. -/
theorem undelimitBlocksAux_budget (fuel : ℕ) (input : List Bool)
    (blocks : List (List Bool))
    (h : undelimitBlocksAux fuel input = some blocks) :
    input.length = 2 * (blocks.map List.length).sum + blocks.length := by
  induction fuel generalizing input blocks with
  | zero =>
    cases input with
    | nil =>
      simp only [undelimitBlocksAux, Option.some.injEq] at h
      subst blocks
      simp
    | cons b input => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    cases input with
    | nil =>
      simp only [undelimitBlocksAux, Option.some.injEq] at h
      subst blocks
      simp
    | cons b input =>
      cases hp : undelimit (b :: input) with
      | none => simp [undelimitBlocksAux, hp] at h
      | some p =>
        cases ht : undelimitBlocksAux fuel p.2 with
        | none => simp [undelimitBlocksAux, hp, ht] at h
        | some tailBlocks =>
          simp only [undelimitBlocksAux, hp, Option.bind_some, ht,
            Option.map_some, Option.some.injEq] at h
          subst blocks
          have hs := undelimit_lengths (b :: input) p.1 p.2 hp
          have hb := ih p.2 tailBlocks ht
          simp only [List.length_cons, List.map_cons, List.sum_cons] at *
          omega

/-- Decoding a list of payloads spends at most twice their total length in value bits. -/
theorem mapM_nat_size_sum_le (blocks : List (List Bool)) (xs : List ℕ)
    (h : blocks.mapM bitDecode = some xs) :
    (xs.map Nat.size).sum ≤ 2 * (blocks.map List.length).sum := by
  induction blocks generalizing xs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst xs
    simp
  | cons block blocks ih =>
    cases hn : (bitDecode block : Option ℕ) with
    | none => simp [List.mapM_cons, hn] at h
    | some n =>
      cases ht : (blocks.mapM bitDecode : Option (List ℕ)) with
      | none => simp [List.mapM_cons, hn, ht] at h
      | some tail =>
        simp only [List.mapM_cons, hn, ht, bind, Option.bind, pure,
          Option.some.injEq] at h
        subst xs
        have hnSize := bitDecode_nat_size_le_twice block n hn
        have htSize := ih tail ht
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Raw natural-list input budgets both decoded values and one mask bit per item. -/
theorem bitDecode_natList_budget (input : List Bool) (xs : List ℕ)
    (h : bitDecode input = some xs) :
    (xs.map Nat.size).sum + xs.length ≤ input.length := by
  change (undelimitBlocks input).bind (fun blocks => blocks.mapM bitDecode) = some xs at h
  cases hp : undelimitBlocks input with
  | none => simp [hp] at h
  | some blocks =>
    simp only [hp, Option.bind_some] at h
    have hl := mapM_some_length bitDecode blocks xs h
    have hs := mapM_nat_size_sum_le blocks xs h
    have hb := undelimitBlocksAux_budget input.length input blocks hp
    omega

/-- A raw SUBSET-SUM input budgets decoded operands, mask length, and target bits. -/
theorem decoded_subsetSum_budget (input : List Bool) (xs : List ℕ) (target : ℕ)
    (h : bitDecode input = some (xs, target)) :
    2 * ((xs.map Nat.size).sum + xs.length) + target.size ≤ input.length := by
  unfold bitDecode instProd at h
  cases hp : undelimit input with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨block, rest⟩
    cases hb : (bitDecode block : Option (List ℕ)) with
    | none => simp [hp, hb] at h
    | some decoded =>
      cases hr : (bitDecode rest : Option ℕ) with
      | none => simp [hp, hb, hr] at h
      | some n =>
        simp only [hp, hb, hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hl := bitDecode_natList_budget block decoded hb
        have hn := bitDecode_nat_size_le rest n hr
        have hpLength := undelimit_lengths input block rest hp
        omega

/-- Every masked sum, including those from short masks, fits the original raw input budget. -/
theorem decoded_selectMask_sum_budget (input mask : List Bool) (xs : List ℕ) (target : ℕ)
    (h : bitDecode input = some (xs, target)) :
    2 * ((selectMask mask xs).sum.size + xs.length) + target.size ≤ input.length := by
  have hs := selectMask_sum_size_le mask xs
  have hb := decoded_subsetSum_budget input xs target h
  omega

/-- In particular, accumulator and target bit lengths together are at most the raw input length. -/
theorem decoded_selectMask_sum_size_add_target_le (input mask : List Bool)
    (xs : List ℕ) (target : ℕ) (h : bitDecode input = some (xs, target)) :
    (selectMask mask xs).sum.size + target.size ≤ input.length := by
  have hb := decoded_selectMask_sum_budget input mask xs target h
  omega

/-- Re-encoding a successfully decoded raw list expands its length by at most a factor of two. -/
theorem bitDecode_natList_encode_length_le_twice (input : List Bool) (xs : List ℕ)
    (h : bitDecode input = some xs) : (bitEncode xs).length ≤ 2 * input.length := by
  rw [natList_bitEncode_length]
  have hb := bitDecode_natList_budget input xs h
  omega

/-- The canonical encoding of a successfully decoded raw pair is less than twice as long. -/
theorem decoded_subsetSum_encode_length_lt_twice (input : List Bool)
    (xs : List ℕ) (target : ℕ) (h : bitDecode input = some (xs, target)) :
    (bitEncode (xs, target)).length < 2 * input.length := by
  unfold bitDecode instProd at h
  cases hp : undelimit input with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨block, rest⟩
    cases hb : (bitDecode block : Option (List ℕ)) with
    | none => simp [hp, hb] at h
    | some decoded =>
      cases hr : (bitDecode rest : Option ℕ) with
      | none => simp [hp, hb, hr] at h
      | some n =>
        simp only [hp, hb, hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hl := bitDecode_natList_encode_length_le_twice block decoded hb
        have hn := bitDecode_nat_size_le_twice rest n hr
        have hpLength := undelimit_lengths input block rest hp
        change (delimit (bitEncode decoded) ++ bitEncode n).length < _
        simp only [List.length_append, length_delimit, nat_bitEncode_length]
        omega

end PNPResearch.RawSubsetSumBounds

#print axioms PNPResearch.RawSubsetSumBounds.bitDecode_nat_size_le
#print axioms PNPResearch.RawSubsetSumBounds.bitDecode_nat_size_le_twice
#print axioms PNPResearch.RawSubsetSumBounds.undelimitBlocksAux_budget
#print axioms PNPResearch.RawSubsetSumBounds.bitDecode_natList_budget
#print axioms PNPResearch.RawSubsetSumBounds.decoded_subsetSum_budget
#print axioms PNPResearch.RawSubsetSumBounds.decoded_selectMask_sum_budget
#print axioms PNPResearch.RawSubsetSumBounds.decoded_selectMask_sum_size_add_target_le
#print axioms PNPResearch.RawSubsetSumBounds.bitDecode_natList_encode_length_le_twice
#print axioms PNPResearch.RawSubsetSumBounds.decoded_subsetSum_encode_length_lt_twice
