import PNPResearch.PolyTimePrimitives
import PNPResearch.RawSubsetSumBounds

/-!
# Polynomial-time decoding of arbitrary raw natural-number payloads

This file uses the actual `Computability.decodeNat` and the pinned
`ComplexityTheory.IsPolyTime` definitions. Raw payloads need not be canonical:
the final false bit supplies an implicit leading one, so `[false]` decodes to 2.
The construction reverses the input and folds a Boolean flag and a binary
natural accumulator. This is supporting infrastructure, not a P-versus-NP proof.
-/

namespace PNPResearch.RawNatDecoder

open BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open PNPResearch.SubsetSumCertificates PNPResearch.RawSubsetSumBounds

lemma boolList_encode_length (bits : List Bool) :
    (bitEncode bits).length = 3 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool,
      ih, List.length_cons, List.length_nil]
    omega

/-- Reversal of a raw bit list is polynomial-time under the actual encoding. -/
theorem isPolyTime_reverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hs : IsPolyTime (fun p : (Bool × List Bool) × Bool => p.2 :: p.1.2) := by
    exact isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_append
  have hf := isPolyTime_foldlCtx
    (isPolyTime_const (α := Bool) ([] : List Bool)) hs Polynomial.X ?_
  · have hp := isPolyTime_pair (isPolyTime_const (α := List Bool) false)
      (isPolyTime_id (α := List Bool))
    simpa only [Function.comp_def, id_eq, List.foldl_flip_cons_eq_append', List.append_nil]
      using isPolyTime_comp hp hf
  · intro a done rem
    simp only [List.foldl_flip_cons_eq_append', List.append_nil, boolList_encode_length,
      List.length_reverse, Polynomial.eval_X, bitEncode_pair, List.length_append,
      length_delimit, bitEncode_bool, List.length_singleton, boolList_encode_length]
    omega

/-- One numerical step, including the exceptional first processed bit. -/
def decodeStep (state : Bool × ℕ) (bit : Bool) : Bool × ℕ :=
  (false, if state.1 then (if bit then 1 else 2)
    else state.2 + state.2 + (if bit then 1 else 0))

lemma decodeNat_cons (bit : Bool) (bits : List Bool) :
    Computability.decodeNat (bit :: bits) =
      if bits.isEmpty then (if bit then 1 else 2)
      else Computability.decodeNat bits + Computability.decodeNat bits +
        (if bit then 1 else 0) := by
  cases bit <;> cases bits <;>
    simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum]

/-- The fold agrees with the existing decoder, including noncanonical payloads. -/
theorem decodeFold_reverse (bits : List Bool) :
    bits.reverse.foldl decodeStep (true, 0) =
      (bits.isEmpty, Computability.decodeNat bits) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, decodeStep, List.isEmpty_cons]
    rw [decodeNat_cons]

/-- Every prefix of the fold has a linearly bounded encoded accumulator. -/
theorem decodeFold_encoding_bound (done : List Bool) :
    (bitEncode (done.foldl decodeStep (true, 0))).length ≤ done.length + 4 := by
  have heq := decodeFold_reverse done.reverse
  simp only [List.reverse_reverse] at heq
  rw [heq]
  simp only [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
    List.length_singleton, nat_bitEncode_length]
  have h := decodeNat_size_le done.reverse
  simp only [List.length_reverse] at h
  omega

/-- The numerical update is a composition of the checked binary-addition machines. -/
theorem isPolyTime_decodeStep :
    IsPolyTime (fun p : (Bool × ℕ) × Bool => decodeStep p.1 p.2) := by
  have hfirst : IsPolyTime (fun p : (Bool × ℕ) × Bool => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hacc : IsPolyTime (fun p : (Bool × ℕ) × Bool => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hbit : IsPolyTime (fun p : (Bool × ℕ) × Bool => p.2) := isPolyTime_snd
  have hstart : IsPolyTime (fun p : (Bool × ℕ) × Bool => if p.2 then (1 : ℕ) else 2) :=
    isPolyTime_ite hbit (isPolyTime_const 1) (isPolyTime_const 2)
  have hvalue : IsPolyTime (fun p : (Bool × ℕ) × Bool => if p.2 then (1 : ℕ) else 0) :=
    isPolyTime_ite hbit (isPolyTime_const 1) (isPolyTime_const 0)
  have htwice : IsPolyTime (fun p : (Bool × ℕ) × Bool => p.1.2 + p.1.2) :=
    isPolyTime_comp (isPolyTime_pair hacc hacc) isPolyTime_addNat
  have hupdate : IsPolyTime (fun p : (Bool × ℕ) × Bool =>
      p.1.2 + p.1.2 + (if p.2 then 1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair htwice hvalue) isPolyTime_addNat
  exact isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_ite hfirst hstart hupdate)

/-- The left fold has a polynomial machine bound because every prefix stays small. -/
theorem isPolyTime_decodeFold :
    IsPolyTime (fun bits : List Bool => bits.foldl decodeStep (true, 0)) := by
  have hprep : IsPolyTime (fun p : (Bool × (Bool × ℕ)) × Bool => (p.1.2, p.2)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hs : IsPolyTime (fun p : (Bool × (Bool × ℕ)) × Bool =>
      decodeStep p.1.2 p.2) := by
    simpa only [Function.comp_def] using isPolyTime_comp hprep isPolyTime_decodeStep
  have hf := isPolyTime_foldlCtx
    (isPolyTime_const (α := Bool) (true, (0 : ℕ))) hs
    (Polynomial.X + Polynomial.C 4) ?_
  · have hp := isPolyTime_pair (isPolyTime_const (α := List Bool) false)
      (isPolyTime_id (α := List Bool))
    simpa only [Function.comp_def, id_eq] using isPolyTime_comp hp hf
  · intro a done rem
    have h := decodeFold_encoding_bound done
    have hn : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_bool,
        List.length_singleton, boolList_encode_length, List.length_append]
      omega
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      using h.trans (Nat.add_le_add_right hn 4)

/-- The actual total raw natural-number decoder is polynomial-time computable. -/
theorem isPolyTime_decodeNat :
    IsPolyTime (Computability.decodeNat : List Bool → ℕ) := by
  have h := isPolyTime_comp
    (isPolyTime_comp isPolyTime_reverse isPolyTime_decodeFold)
    (isPolyTime_snd (α := Bool) (β := ℕ))
  simpa only [Function.comp_def, decodeFold_reverse] using h

end PNPResearch.RawNatDecoder

#print axioms PNPResearch.RawNatDecoder.isPolyTime_reverse
#print axioms PNPResearch.RawNatDecoder.decodeFold_reverse
#print axioms PNPResearch.RawNatDecoder.decodeFold_encoding_bound
#print axioms PNPResearch.RawNatDecoder.isPolyTime_decodeStep
#print axioms PNPResearch.RawNatDecoder.isPolyTime_decodeFold
#print axioms PNPResearch.RawNatDecoder.isPolyTime_decodeNat
