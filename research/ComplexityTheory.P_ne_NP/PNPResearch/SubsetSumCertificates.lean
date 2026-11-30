import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Size
import Lean.Elab.Tactic.Omega

/-!
# Certificates for binary SUBSET-SUM

Semantic and size lemmas for the actual `BitstringEncoding` used by
`FormalConjectures.Millennium.PvsNP` at formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.

These lemmas handle arbitrary successfully decoded inputs, including
noncanonical encodings of natural numbers. They do not assert polynomial-time
computability of a verifier and do not prove or refute P versus NP.
-/

namespace PNPResearch.SubsetSumCertificates

open BitstringEncoding
open scoped List

/-- Successful parsing of a delimited block identifies the consumed prefix. -/
theorem undelimit_sound (input block rest : List Bool)
    (h : undelimit input = some (block, rest)) :
    input = delimit block ++ rest := by
  match input with
  | [] => simp [undelimit] at h
  | false :: tail =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: [] => simp [undelimit] at h
  | true :: b :: tail =>
    cases ht : undelimit tail with
    | none => simp [undelimit, ht] at h
    | some p =>
      have hs := undelimit_sound tail p.1 p.2 ht
      simp only [undelimit, ht, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [delimit, hs]
termination_by input.length

/-- At least one input bit is consumed by every successfully parsed block. -/
theorem undelimit_lengths (input block rest : List Bool)
    (h : undelimit input = some (block, rest)) :
    input.length = 2 * block.length + 1 + rest.length := by
  rw [undelimit_sound input block rest h, List.length_append, length_delimit]

/-- A successful block parser never produces more blocks than input bits. -/
theorem undelimitBlocksAux_length_le (fuel : ℕ) (input : List Bool)
    (blocks : List (List Bool))
    (h : undelimitBlocksAux fuel input = some blocks) :
    blocks.length ≤ input.length := by
  induction fuel generalizing input blocks with
  | zero =>
    cases input with
    | nil => simpa [undelimitBlocksAux] using h.symm
    | cons b input => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    cases input with
    | nil => simpa [undelimitBlocksAux] using h.symm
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
          simp only [List.length_cons] at *
          omega

/-- Mapping a partial decoder preserves the number of successfully decoded items. -/
theorem mapM_some_length {α β : Type} (f : α → Option β) (xs : List α)
    (ys : List β) (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some tail =>
        simp only [List.mapM_cons, hx, ht, bind, Option.bind, pure,
          Option.some.injEq] at h
        subst ys
        simp only [List.length_cons, ih tail ht]

/-- Any successful list decoding has at most one item per input bit. -/
theorem bitDecode_list_length_le {α : Type} [BitstringEncoding α]
    (input : List Bool) (xs : List α)
    (h : bitDecode input = some xs) : xs.length ≤ input.length := by
  change (undelimitBlocks input).bind (fun blocks => blocks.mapM bitDecode) = some xs at h
  cases hp : undelimitBlocks input with
  | none => simp [hp] at h
  | some blocks =>
    simp only [hp, Option.bind_some] at h
    have hl := mapM_some_length bitDecode blocks xs h
    have hb := undelimitBlocksAux_length_le input.length input blocks hp
    omega

/-- A decoded SUBSET-SUM input has enough bits to hold one mask bit per number. -/
theorem decoded_subsetSum_length_le (input : List Bool) (xs : List ℕ) (target : ℕ)
    (h : bitDecode input = some (xs, target)) : xs.length ≤ input.length := by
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
        have hl := bitDecode_list_length_le block decoded hb
        have hs := undelimit_lengths input block rest hp
        omega

/-- Select list entries using one Boolean per position. Extra input is ignored. -/
def selectMask {α : Type} : List Bool → List α → List α
  | [], _ => []
  | _, [] => []
  | b :: mask, x :: xs =>
      if b then x :: selectMask mask xs else selectMask mask xs

/-- Selecting entries always returns a sublist, even for a short mask. -/
theorem selectMask_sublist {α : Type} (mask : List Bool) (xs : List α) :
    selectMask mask xs <+ xs := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp [selectMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp [selectMask]
    | cons b mask =>
      cases b with
      | false => exact List.Sublist.cons x (ih mask)
      | true => exact List.Sublist.cons_cons x (ih mask)

/-- Every sublist has a certificate mask with exactly one bit per original item. -/
theorem mask_exists_of_sublist {α : Type} {ys xs : List α} (h : ys <+ xs) :
    ∃ mask : List Bool, mask.length = xs.length ∧ selectMask mask xs = ys := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons x h ih =>
    obtain ⟨mask, hlen, hselect⟩ := ih
    exact ⟨false :: mask, by simp [hlen], hselect⟩
  | cons_cons x h ih =>
    obtain ⟨mask, hlen, hselect⟩ := ih
    exact ⟨true :: mask, by simp [hlen], by simp [selectMask, hselect]⟩

/-- Exact-length masks characterize sublists, including lists with repeated values. -/
theorem sublist_iff_mask {α : Type} (ys xs : List α) :
    ys <+ xs ↔ ∃ mask : List Bool,
      mask.length = xs.length ∧ selectMask mask xs = ys := by
  constructor
  · exact mask_exists_of_sublist
  · rintro ⟨mask, _, rfl⟩
    exact selectMask_sublist mask xs

/-- Boolean-mask certificates characterize the usual sublist definition of SUBSET-SUM. -/
theorem subsetSum_iff_mask (xs : List ℕ) (target : ℕ) :
    (∃ ys ∈ xs.sublists, ys.sum = target) ↔
      ∃ mask : List Bool, mask.length = xs.length ∧
        (selectMask mask xs).sum = target := by
  constructor
  · rintro ⟨ys, hys, hsum⟩
    obtain ⟨mask, hlen, hselect⟩ := mask_exists_of_sublist (List.mem_sublists.mp hys)
    exact ⟨mask, hlen, by simpa [hselect] using hsum⟩
  · rintro ⟨mask, hlen, hsum⟩
    exact ⟨selectMask mask xs, List.mem_sublists.mpr (selectMask_sublist mask xs), hsum⟩

/-- For successfully decoded inputs, certificates fit the linear logical witness bound. -/
theorem decoded_subsetSum_iff_bounded_mask (input : List Bool) (xs : List ℕ) (target : ℕ)
    (h : bitDecode input = some (xs, target)) :
    (∃ ys ∈ xs.sublists, ys.sum = target) ↔
      ∃ mask : List Bool, mask.length ≤ input.length ∧ mask.length = xs.length ∧
        (selectMask mask xs).sum = target := by
  rw [subsetSum_iff_mask]
  constructor
  · rintro ⟨mask, hlen, hsum⟩
    exact ⟨mask, hlen ▸ decoded_subsetSum_length_le input xs target h, hlen, hsum⟩
  · rintro ⟨mask, _, hlen, hsum⟩
    exact ⟨mask, hlen, hsum⟩

/-- The bit length of a sum is bounded by the sum of the operand bit lengths. -/
theorem nat_size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · subst a; simp
  by_cases hb : b = 0
  · subst b; simp
  have hsa : 1 ≤ a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
  have hsb : 1 ≤ b.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hb)
  apply Nat.size_le.mpr
  calc
    a + b < 2 ^ a.size + 2 ^ b.size :=
      Nat.add_lt_add (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ ≤ 2 ^ max a.size b.size + 2 ^ max a.size b.size :=
      Nat.add_le_add
        (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    _ = 2 ^ (max a.size b.size + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Every masked partial sum has bit length bounded by the original numbers' bit budget. -/
theorem selectMask_sum_size_le (mask : List Bool) (xs : List ℕ) :
    (selectMask mask xs).sum.size ≤ (xs.map Nat.size).sum := by
  induction xs generalizing mask with
  | nil => cases mask <;> simp [selectMask]
  | cons x xs ih =>
    cases mask with
    | nil => simp [selectMask]
    | cons b mask =>
      cases b with
      | false =>
        have ht := ih mask
        simpa only [selectMask, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons] using ht.trans (Nat.le_add_left _ _)
      | true =>
        simpa only [selectMask, ↓reduceIte, List.sum_cons, List.map_cons] using
          (nat_size_add_le x (selectMask mask xs).sum).trans
            (Nat.add_le_add_left (ih mask) x.size)

/-- Canonical natural encodings have exactly `Nat.size` bits.

This elementary calculation also appears in the existing repository's
`Arxiv.2610.08796.exists_isPolyTime_bayesNash.R3.H4.lean` length helper.
-/
theorem nat_bitEncode_length (n : ℕ) : (bitEncode n).length = n.size := by
  have hpos : ∀ p : PosNum, (Computability.encodePosNum p).length = p.natSize := by
    intro p
    induction p <;> simp_all [Computability.encodePosNum, PosNum.natSize]
  have hnum : ∀ m : Num, (Computability.encodeNum m).length = m.natSize := by
    intro m
    cases m with
    | zero => rfl
    | pos p => exact hpos p
  calc
    (bitEncode n).length = (n : Num).natSize := hnum (n : Num)
    _ = n.size := by rw [Num.natSize_to_nat, Num.to_of_nat]

/-- Exact canonical binary input size of a list of natural numbers. -/
theorem natList_bitEncode_length (xs : List ℕ) :
    (bitEncode xs).length = 2 * (xs.map Nat.size).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (delimit (bitEncode x) ++ bitEncode xs).length = _
    simp only [List.length_append, length_delimit, nat_bitEncode_length, ih,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The canonical encoding of a masked sum is no larger than that of the number list. -/
theorem selectMask_sum_encoding_length_le (mask : List Bool) (xs : List ℕ) :
    (bitEncode (selectMask mask xs).sum).length ≤ (bitEncode xs).length := by
  rw [nat_bitEncode_length, natList_bitEncode_length]
  have h := selectMask_sum_size_le mask xs
  omega

/-- The proposed raw binary SUBSET-SUM decision problem. Malformed pairs are rejected. -/
def subsetSum (input : List Bool) : Bool :=
  match (bitDecode input : Option (List ℕ × ℕ)) with
  | none => false
  | some (xs, target) => xs.sublists.any (fun ys => ys.sum == target)

/-- A concrete mask verifier. No running-time claim is made here. -/
def verifyMask (p : List Bool × List Bool) : Bool :=
  match (bitDecode p.1 : Option (List ℕ × ℕ)) with
  | none => false
  | some (xs, target) =>
      p.2.length == xs.length && (selectMask p.2 xs).sum == target

/-- Correctness and a linear witness bound for the explicit raw-input mask verifier.

To prove membership in the actual formal `NP`, it remains to prove that
`verifyMask` is `IsPolyTime` under the pinned machine model and encodings.
-/
theorem subsetSum_iff_exists_bounded_certificate (input : List Bool) :
    subsetSum input = true ↔
      ∃ mask : List Bool, mask.length ≤ input.length ∧ verifyMask (input, mask) = true := by
  cases hd : (bitDecode input : Option (List ℕ × ℕ)) with
  | none => simp [subsetSum, verifyMask, hd]
  | some p =>
    rcases p with ⟨xs, target⟩
    simpa [subsetSum, verifyMask, hd] using
      decoded_subsetSum_iff_bounded_mask input xs target hd

end PNPResearch.SubsetSumCertificates

#print axioms PNPResearch.SubsetSumCertificates.decoded_subsetSum_length_le
#print axioms PNPResearch.SubsetSumCertificates.sublist_iff_mask
#print axioms PNPResearch.SubsetSumCertificates.subsetSum_iff_mask
#print axioms PNPResearch.SubsetSumCertificates.decoded_subsetSum_iff_bounded_mask
#print axioms PNPResearch.SubsetSumCertificates.nat_size_add_le
#print axioms PNPResearch.SubsetSumCertificates.selectMask_sum_size_le
#print axioms PNPResearch.SubsetSumCertificates.selectMask_sum_encoding_length_le
#print axioms PNPResearch.SubsetSumCertificates.subsetSum_iff_exists_bounded_certificate
