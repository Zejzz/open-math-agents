import PNPResearch.PolyTimePrimitives
import PNPResearch.SubsetSumCertificates

/-!
# A polynomial-time parser for raw sequences of delimited blocks

Developed for @Zejzz with ChatGPT, 30 November 2026.
Apache License 2.0.

This module gives a total streaming parser for the actual `undelimitBlocks`
encoding. A Boolean tag distinguishes successful decoding from malformed raw
input. Its polynomial-time theorem uses the concrete `FinTM2` model through the
native combinators in `PolyTimePrimitives`.
-/

namespace PNPResearch.RawBlocksParser

open BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof

/-- Payload-next flag, boundary flag, current payload, and completed blocks. -/
abbrev ParseState := Bool × (Bool × (List Bool × List (List Bool)))

def initial : ParseState := (false, (true, ([], [])))

def step (s : ParseState) (b : Bool) : ParseState :=
  if s.1 then
    (false, (false, (s.2.2.1 ++ [b], s.2.2.2)))
  else if b then
    (true, (false, s.2.2))
  else
    (false, (true, ([], s.2.2.2 ++ [s.2.2.1])))

def finish (s : ParseState) : Bool × List (List Bool) :=
  if s.2.1 then (true, s.2.2.2) else (false, [])

def totalUndelimitBlocks (input : List Bool) : Bool × List (List Bool) :=
  finish (input.foldl step initial)

/-- Payload bits with their escape markers, without a final block terminator. -/
def stuff : List Bool → List Bool
  | [] => []
  | b :: bs => true :: b :: stuff bs

theorem stuff_append (xs ys : List Bool) : stuff (xs ++ ys) = stuff xs ++ stuff ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [stuff, ih]

theorem delimit_eq_stuff (xs : List Bool) : delimit xs = stuff xs ++ [false] := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [delimit, stuff, ih]

/-- The raw prefix represented by any parser state. -/
def represented (s : ParseState) : List Bool :=
  (s.2.2.2.map delimit).flatten ++ stuff s.2.2.1 ++ if s.1 then [true] else []

theorem represented_step (s : ParseState) (b : Bool) :
    represented (step s b) = represented s ++ [b] := by
  rcases s with ⟨pending, boundary, payload, blocks⟩
  cases pending <;> cases b <;>
    simp [represented, step, stuff_append, stuff, List.map_append,
      List.flatten_append, delimit_eq_stuff, List.append_assoc]

theorem represented_fold (input : List Bool) (s : ParseState) :
    represented (input.foldl step s) = represented s ++ input := by
  induction input generalizing s with
  | nil => simp
  | cons b input ih =>
    simp only [List.foldl_cons, ih, represented_step, List.append_assoc,
      List.singleton_append]

theorem step_boundary (s : ParseState) (b : Bool)
    (h : (step s b).2.1 = true) :
    (step s b).1 = false ∧ (step s b).2.2.1 = [] := by
  rcases s with ⟨pending, boundary, payload, blocks⟩
  cases pending <;> cases b <;> simp_all [step]

theorem fold_boundary (input : List Bool) (s : ParseState)
    (hs : s.2.1 = true → s.1 = false ∧ s.2.2.1 = [])
    (h : (input.foldl step s).2.1 = true) :
    (input.foldl step s).1 = false ∧ (input.foldl step s).2.2.1 = [] := by
  induction input generalizing s with
  | nil => exact hs h
  | cons b input ih =>
    exact ih (step s b) (step_boundary s b) h

theorem fold_delimit (payload current : List Bool) (blocks : List (List Bool))
    (boundary : Bool) :
    (delimit payload).foldl step (false, (boundary, (current, blocks))) =
      (false, (true, ([], blocks ++ [current ++ payload]))) := by
  induction payload generalizing current blocks boundary with
  | nil => simp [delimit, step]
  | cons b payload ih =>
    change (delimit payload).foldl step
      (false, (false, (current ++ [b], blocks))) = _
    rw [ih]
    simp [List.append_assoc]

theorem fold_blocks (blocks acc : List (List Bool)) :
    ((blocks.map delimit).flatten).foldl step (false, (true, ([], acc))) =
      (false, (true, ([], acc ++ blocks))) := by
  induction blocks generalizing acc with
  | nil => simp
  | cons block blocks ih =>
    simp only [List.map_cons, List.flatten_cons, List.foldl_append, fold_delimit,
      List.nil_append, ih, List.append_assoc, List.singleton_append]

/-- Successful parsing consumes precisely the concatenation of the returned blocks. -/
theorem undelimitBlocksAux_sound (fuel : ℕ) (input : List Bool)
    (blocks : List (List Bool)) (h : undelimitBlocksAux fuel input = some blocks) :
    input = (blocks.map delimit).flatten := by
  induction fuel generalizing input blocks with
  | zero =>
    cases input with
    | nil =>
      simp only [undelimitBlocksAux, Option.some.injEq] at h
      subst blocks
      rfl
    | cons b input => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
    cases input with
    | nil =>
      simp only [undelimitBlocksAux, Option.some.injEq] at h
      subst blocks
      rfl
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
          have hs := SubsetSumCertificates.undelimit_sound (b :: input) p.1 p.2 hp
          rw [hs, ih p.2 tailBlocks ht]
          rfl

/-- The streaming parser agrees with the actual partial decoder on every raw input. -/
theorem totalUndelimitBlocks_spec (input : List Bool) :
    totalUndelimitBlocks input =
      match undelimitBlocks input with
      | none => (false, [])
      | some blocks => (true, blocks) := by
  cases hd : undelimitBlocks input with
  | none =>
    by_cases hb : (input.foldl step initial).2.1 = true
    · have hstate := fold_boundary input initial (by simp [initial]) hb
      have hrepr := represented_fold input initial
      change ((input.foldl step initial).2.2.2.map delimit).flatten ++
        stuff (input.foldl step initial).2.2.1 ++
        (if (input.foldl step initial).1 then [true] else []) = input at hrepr
      rw [hstate.1, hstate.2] at hrepr
      simp only [Bool.false_eq_true, ↓reduceIte, stuff, List.append_nil] at hrepr
      have hdecode := undelimitBlocks_flatten_delimit (input.foldl step initial).2.2.2
      rw [hrepr, hd] at hdecode
      contradiction
    · simp [totalUndelimitBlocks, finish, hb]
  | some blocks =>
    have hs := undelimitBlocksAux_sound input.length input blocks hd
    rw [hs]
    simp only [totalUndelimitBlocks, initial, fold_blocks, List.nil_append, finish,
      ↓reduceIte]

/-- Stored payload bits plus one unit for every completed block. -/
def weight (s : ParseState) : ℕ :=
  s.2.2.1.length + (s.2.2.2.map List.length).sum + s.2.2.2.length

theorem weight_step (s : ParseState) (b : Bool) : weight (step s b) ≤ weight s + 1 := by
  rcases s with ⟨pending, boundary, payload, blocks⟩
  cases pending <;> cases b <;>
    simp [weight, step, List.length_append, List.map_append, List.sum_append] <;> omega

theorem weight_fold (input : List Bool) (s : ParseState) :
    weight (input.foldl step s) ≤ weight s + input.length := by
  induction input generalizing s with
  | nil => simp
  | cons b input ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ht := ih (step s b)
    have hs := weight_step s b
    omega

theorem boolList_encode_length (input : List Bool) :
    (bitEncode input).length = 3 * input.length := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    simp only [bitEncode_cons, bitEncode_bool, List.length_append, length_delimit,
      List.length_cons, List.length_nil, ih]
    omega

theorem blocks_encode_length (blocks : List (List Bool)) :
    (bitEncode blocks).length = 6 * (blocks.map List.length).sum + blocks.length := by
  induction blocks with
  | nil => rfl
  | cons block blocks ih =>
    simp only [bitEncode_cons, List.length_append, length_delimit, boolList_encode_length,
      ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem state_encode_length (s : ParseState) :
    (bitEncode s).length =
      6 * s.2.2.1.length + 6 * (s.2.2.2.map List.length).sum + s.2.2.2.length + 7 := by
  rcases s with ⟨pending, boundary, payload, blocks⟩
  simp only [bitEncode_pair, bitEncode_bool, List.length_append, length_delimit,
    List.length_cons, List.length_nil, boolList_encode_length, blocks_encode_length]
  omega

/-- All state encodings during the fold have length linear in the raw prefix length. -/
theorem fold_encode_length (input : List Bool) :
    (bitEncode (input.foldl step initial)).length ≤ 6 * input.length + 7 := by
  rw [state_encode_length]
  have h := weight_fold input initial
  have hzero : weight initial = 0 := rfl
  rw [hzero, Nat.zero_add] at h
  unfold weight at h
  omega

theorem isPolyTime_step : IsPolyTime (fun p : ParseState × Bool => step p.1 p.2) := by
  have hpending : IsPolyTime (fun p : ParseState × Bool => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have hdata : IsPolyTime (fun p : ParseState × Bool => p.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd
  have hcurrent : IsPolyTime (fun p : ParseState × Bool => p.1.2.2.1) :=
    isPolyTime_comp hdata isPolyTime_fst
  have hblocks : IsPolyTime (fun p : ParseState × Bool => p.1.2.2.2) :=
    isPolyTime_comp hdata isPolyTime_snd
  have hbit : IsPolyTime (fun p : ParseState × Bool => p.2) := isPolyTime_snd
  have happendCurrent : IsPolyTime (fun p : ParseState × Bool => p.1.2.2.1 ++ [p.2]) :=
    isPolyTime_comp
      (isPolyTime_pair hcurrent (isPolyTime_comp hbit isPolyTime_singleton))
      isPolyTime_append
  have happendBlock : IsPolyTime
      (fun p : ParseState × Bool => p.1.2.2.2 ++ [p.1.2.2.1]) :=
    isPolyTime_comp
      (isPolyTime_pair hblocks (isPolyTime_comp hcurrent isPolyTime_singleton))
      isPolyTime_append
  exact isPolyTime_ite hpending
    (isPolyTime_pair (isPolyTime_const false)
      (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair happendCurrent hblocks)))
    (isPolyTime_ite hbit
      (isPolyTime_pair (isPolyTime_const true) (isPolyTime_pair (isPolyTime_const false) hdata))
      (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair (isPolyTime_const true)
          (isPolyTime_pair (isPolyTime_const []) happendBlock))))

theorem isPolyTime_finish : IsPolyTime finish := by
  have hboundary : IsPolyTime (fun s : ParseState => s.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hblocks : IsPolyTime (fun s : ParseState => s.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  exact isPolyTime_ite hboundary
    (isPolyTime_pair (isPolyTime_const true) hblocks) (isPolyTime_const (false, []))

theorem isPolyTime_fold : IsPolyTime (fun input : List Bool => input.foldl step initial) := by
  have hstep : IsPolyTime (fun p : (Bool × ParseState) × Bool => step p.1.2 p.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_step
  let B : Polynomial ℕ := Polynomial.C 6 * Polynomial.X + Polynomial.C 7
  have hfold : IsPolyTime
      (fun p : Bool × List Bool => p.2.foldl step initial) := by
    refine isPolyTime_foldlCtx (isPolyTime_const initial) hstep B ?_
    intro a done rem
    change (bitEncode (done.foldl step initial)).length ≤
      B.eval (bitEncode (a, done ++ rem)).length
    have hlen : done.length ≤ (bitEncode (a, done ++ rem)).length := by
      simp only [bitEncode_pair, bitEncode_bool, List.length_append, length_delimit,
        List.length_cons, List.length_nil, boolList_encode_length]
      omega
    have hbound := fold_encode_length done
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hpair : IsPolyTime (fun input : List Bool => (false, input)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hcomp := isPolyTime_comp hpair hfold
  exact hcomp

/-- The total raw block parser is polynomial-time in the concrete machine model. -/
theorem isPolyTime_totalUndelimitBlocks : IsPolyTime totalUndelimitBlocks := by
  have h := isPolyTime_comp isPolyTime_fold isPolyTime_finish
  exact h

end PNPResearch.RawBlocksParser

#print axioms PNPResearch.RawBlocksParser.totalUndelimitBlocks_spec
#print axioms PNPResearch.RawBlocksParser.fold_encode_length
#print axioms PNPResearch.RawBlocksParser.isPolyTime_totalUndelimitBlocks
