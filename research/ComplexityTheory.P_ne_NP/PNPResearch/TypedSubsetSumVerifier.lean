import PNPResearch.PolyTimePrimitives
import PNPResearch.SubsetSumCertificates

/-!
# Polynomial-time verification of typed binary SUBSET-SUM certificates

This module uses the actual pinned FinTM2 complexity predicate and the mask
selection function from SubsetSumCertificates. It proves no lower bound.
-/

namespace PNPResearch.TypedSubsetSumVerifier

open Turing Computability ComplexityTheory BitstringEncoding
open PolyTimeSqrtH4Proof
open PNPResearch.SubsetSumCertificates

/-- The head of a Boolean mask, defaulting to false, together with its tail. -/
def maskUncons : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

private abbrev maskUnconsTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .peek () (fun _ b => b) <|
    .branch (fun s => s.isSome)
      (.load (fun _ => none) .halt)
      (.push () (fun _ => false) <|
        .push () (fun _ => false) <|
        .push () (fun _ => true) <|
        .load (fun _ => none) .halt)

/-- A nonempty mask already has the encoding of its head-tail pair.
The empty mask is replaced by the fixed default pair in one transition. -/
theorem isPolyTime_maskUncons : IsPolyTime maskUncons := by
  refine ⟨{
    tm := maskUnconsTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun mask => ?_
  }⟩
  change TM2OutputsInTime maskUnconsTM
    ((bitEncode mask).map (Equiv.refl Bool).invFun)
    (some ((bitEncode (maskUncons mask)).map (Equiv.refl Bool).invFun))
    ((1 : Polynomial ℕ).eval (bitEncode mask).length)
  simp only [Equiv.refl, List.map_id, Polynomial.eval_one]
  refine { steps := 1, steps_le_m := le_rfl, evals_in_steps := ?_ }
  change TM2.step maskUnconsTM.m (initList maskUnconsTM (bitEncode mask)) =
    some (haltList maskUnconsTM (bitEncode (maskUncons mask)))
  cases mask with
  | nil =>
    simp [maskUncons, maskUnconsTM, TM2.step, TM2.stepAux, initList, haltList,
      bitEncode_nil, bitEncode_pair, bitEncode_bool, delimit]
    congr 2
  | cons b bs =>
    simp [maskUncons, maskUnconsTM, TM2.step, TM2.stepAux, initList, haltList,
      bitEncode_cons, bitEncode_pair, bitEncode_bool, delimit]
    rfl

/-- Unused mask suffix and the selected sum accumulated so far. -/
abbrev ScanState := List Bool × ℕ

def scanStep (p : (List Bool × ScanState) × ℕ) : ScanState :=
  let u := maskUncons p.1.2.1
  (u.2, p.1.2.2 + if u.1 then p.2 else 0)

theorem isPolyTime_scanStep : IsPolyTime scanStep := by
  have hm : IsPolyTime (fun p : (List Bool × ScanState) × ℕ => p.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst
  have hu := isPolyTime_comp hm isPolyTime_maskUncons
  have ht := isPolyTime_comp hu isPolyTime_snd
  have hb := isPolyTime_comp hu isPolyTime_fst
  have ha : IsPolyTime (fun p : (List Bool × ScanState) × ℕ => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hx := isPolyTime_ite hb isPolyTime_snd (isPolyTime_const 0)
  exact isPolyTime_pair ht (isPolyTime_comp (isPolyTime_pair ha hx) isPolyTime_addNat)

/-- The scan consumes one mask position per list entry and adds precisely the
selected entries. Short masks contribute nothing after they are exhausted. -/
theorem scan_fold (context mask : List Bool) (xs : List ℕ) (acc : ℕ) :
    xs.foldl (fun s x => scanStep ((context, s), x)) (mask, acc) =
      (mask.drop xs.length, acc + (selectMask mask xs).sum) := by
  induction xs generalizing mask acc with
  | nil => cases mask <;> simp [selectMask]
  | cons x xs ih =>
    rw [List.foldl_cons]
    cases mask with
    | nil =>
      change xs.foldl (fun s x => scanStep ((context, s), x)) ([], acc) = ([], acc)
      simpa only [List.drop_nil, selectMask, List.sum_nil, Nat.add_zero] using ih [] acc
    | cons b mask =>
      cases b with
      | false =>
        change xs.foldl (fun s x => scanStep ((context, s), x)) (mask, acc) =
          (mask.drop xs.length, acc + (selectMask mask xs).sum)
        exact ih mask acc
      | true =>
        change xs.foldl (fun s x => scanStep ((context, s), x)) (mask, acc + x) =
          (mask.drop xs.length, acc + (x + (selectMask mask xs).sum))
        rw [ih, Nat.add_assoc]

theorem bitEncode_drop_length_le {α : Type} [BitstringEncoding α]
    (xs : List α) (n : ℕ) :
    (bitEncode (xs.drop n)).length ≤ (bitEncode xs).length := by
  have h := congrArg List.length (bitEncode_append (xs.take n) (xs.drop n))
  rw [List.take_append_drop, List.length_append] at h
  omega

/-- Polynomial-time summation of the entries selected by an arbitrary mask. -/
theorem isPolyTime_maskedSum :
    IsPolyTime (fun p : List Bool × List ℕ => (selectMask p.1 p.2).sum) := by
  have hinit : IsPolyTime (fun mask : List Bool => (mask, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const 0)
  have hfold : IsPolyTime (fun p : List Bool × List ℕ =>
      p.2.foldl (fun s x => scanStep ((p.1, s), x)) (p.1, 0)) := by
    refine isPolyTime_foldlCtx hinit isPolyTime_scanStep Polynomial.X ?_
    intro mask done rem
    rw [scan_fold, Nat.zero_add]
    simp only [Polynomial.eval_X, bitEncode_pair, List.length_append,
      length_delimit, bitEncode_append]
    have hm := bitEncode_drop_length_le mask done.length
    have hs := selectMask_sum_encoding_length_le mask done
    omega
  have hout := isPolyTime_comp hfold isPolyTime_snd
  simpa only [scan_fold, Nat.zero_add] using hout

theorem isPolyTime_natEq : IsPolyTime (fun p : ℕ × ℕ => p.1 == p.2) := by
  have hge := isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst)
    isPolyTime_leNat
  have h := isPolyTime_ite isPolyTime_leNat hge (isPolyTime_const false)
  have heq : (fun p : ℕ × ℕ => p.1 == p.2) =
      (fun p => if decide (p.1 ≤ p.2) then decide (p.2 ≤ p.1) else false) := by
    funext ⟨a, b⟩
    rw [Bool.beq_eq_decide_eq]
    by_cases hab : a = b
    · subst b; simp
    · by_cases hle : a ≤ b
      · have hge : ¬ b ≤ a := by omega
        simp [hab, hle, hge]
      · simp [hab, hle]
  rw [heq]
  exact h

/-- The typed Boolean core of the raw-input verifier. -/
def typedVerifier (p : (List Bool × List ℕ) × ℕ) : Bool :=
  p.1.1.length == p.1.2.length && (selectMask p.1.1 p.1.2).sum == p.2

theorem isPolyTime_typedVerifier : IsPolyTime typedVerifier := by
  have hm : IsPolyTime (fun p : (List Bool × List ℕ) × ℕ => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hx : IsPolyTime (fun p : (List Bool × List ℕ) × ℕ => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hml := isPolyTime_comp hm isPolyTime_listLength
  have hxl := isPolyTime_comp hx isPolyTime_listLength
  have hlen := isPolyTime_comp (isPolyTime_pair hml hxl) isPolyTime_natEq
  have hsum : IsPolyTime (fun p : (List Bool × List ℕ) × ℕ =>
      (selectMask p.1.1 p.1.2).sum) :=
    isPolyTime_comp (f := Prod.fst)
      (g := fun p : List Bool × List ℕ => (selectMask p.1 p.2).sum)
      isPolyTime_fst isPolyTime_maskedSum
  have heq := isPolyTime_comp (isPolyTime_pair hsum isPolyTime_snd) isPolyTime_natEq
  have h := isPolyTime_ite hlen heq (isPolyTime_const false)
  have hfn : typedVerifier =
      (fun p => if p.1.1.length == p.1.2.length then
        (selectMask p.1.1 p.1.2).sum == p.2 else false) := by
    funext p
    dsimp only [typedVerifier]
    cases p.1.1.length == p.1.2.length <;> rfl
  rw [hfn]
  exact h

/-- Successful raw decoding identifies the original verifier with this typed core. -/
theorem verifyMask_of_decoded (input mask : List Bool) (xs : List ℕ) (target : ℕ)
    (h : bitDecode input = some (xs, target)) :
    verifyMask (input, mask) = typedVerifier ((mask, xs), target) := by
  simp [verifyMask, h, typedVerifier]

/-- The exact Boolean expression used after decoding in `verifyMask` is polynomial time. -/
theorem isPolyTime_typedCore :
    IsPolyTime (fun p : (List Bool × List ℕ) × ℕ =>
      p.1.1.length == p.1.2.length && (selectMask p.1.1 p.1.2).sum == p.2) :=
  isPolyTime_typedVerifier

end PNPResearch.TypedSubsetSumVerifier
