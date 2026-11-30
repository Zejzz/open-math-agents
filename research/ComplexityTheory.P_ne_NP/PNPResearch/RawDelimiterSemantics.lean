import FormalConjecturesForMathlib.Computability.BitstringEncoding
import Lean.Elab.Tactic.Omega

/-!
# A total streaming parser for the actual bitstring delimiter

Developed for @Zejzz with ChatGPT, 30 November 2026.
Apache License 2.0.

The fold below processes every raw input, including missing terminators and
dangling escape bits. Its final result agrees with `BitstringEncoding.undelimit`.
Machine-model polynomial-time computability is proved in `RawDelimiterParser`.
-/

namespace PNPResearch.RawDelimiterParser

open BitstringEncoding

/-- Done flag, payload-next flag, payload and unconsumed remainder. -/
abbrev ParseState := Bool × (Bool × (List Bool × List Bool))

def initial : ParseState := (false, (false, ([], [])))

def step (s : ParseState) (b : Bool) : ParseState :=
  if s.1 then
    (true, (false, (s.2.2.1, s.2.2.2 ++ [b])))
  else if s.2.1 then
    (false, (false, (s.2.2.1 ++ [b], s.2.2.2)))
  else if b then
    (false, (true, s.2.2))
  else
    (true, (false, s.2.2))

def finish (s : ParseState) : Bool × (List Bool × List Bool) :=
  if s.1 then (true, s.2.2) else (false, ([], []))

def totalUndelimit (input : List Bool) : Bool × (List Bool × List Bool) :=
  finish (input.foldl step initial)

theorem fold_done (input payload rest : List Bool) :
    input.foldl step (true, (false, (payload, rest))) =
      (true, (false, (payload, rest ++ input))) := by
  induction input generalizing rest with
  | nil => simp
  | cons b input ih =>
    simpa [List.foldl_cons, step, List.append_assoc] using ih (rest ++ [b])

theorem finish_fold (input payload : List Bool) :
    finish (input.foldl step (false, (false, (payload, [])))) =
      match undelimit input with
      | none => (false, ([], []))
      | some p => (true, (payload ++ p.1, p.2)) := by
  match input with
  | [] => rfl
  | false :: rest =>
    simp [List.foldl_cons, step, fold_done, finish, undelimit]
  | true :: [] => rfl
  | true :: b :: rest =>
    change finish (rest.foldl step (false, (false, (payload ++ [b], [])))) = _
    rw [finish_fold rest (payload ++ [b])]
    cases h : undelimit rest with
    | none => simp [undelimit, h]
    | some p =>
      rcases p with ⟨block, tail⟩
      simp [undelimit, h, List.append_assoc]
termination_by input.length

theorem totalUndelimit_spec (input : List Bool) :
    totalUndelimit input =
      match undelimit input with
      | none => (false, ([], []))
      | some p => (true, p) := by
  simpa [totalUndelimit, initial] using finish_fold input []

def weight (s : ParseState) : ℕ := s.2.2.1.length + s.2.2.2.length

theorem weight_step (s : ParseState) (b : Bool) :
    weight (step s b) ≤ weight s + 1 := by
  rcases s with ⟨done, pending, payload, rest⟩
  cases done <;> cases pending <;> cases b <;>
    simp [weight, step, List.length_append] <;> omega

theorem weight_fold (input : List Bool) (s : ParseState) :
    weight (input.foldl step s) ≤ weight s + input.length := by
  induction input generalizing s with
  | nil => simp
  | cons b input ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (step s b)
    have hs := weight_step s b
    omega

theorem boolList_encode_length (input : List Bool) :
    (bitEncode input).length = 3 * input.length := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    change (delimit [b] ++ bitEncode input).length = 3 * (input.length + 1)
    rw [List.length_append, length_delimit, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem state_encode_length (s : ParseState) :
    (bitEncode s).length = 6 * s.2.2.1.length + 3 * s.2.2.2.length + 7 := by
  rcases s with ⟨done, pending, payload, rest⟩
  change (delimit [done] ++
    (delimit [pending] ++ (delimit (bitEncode payload) ++ bitEncode rest))).length = _
  simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
    boolList_encode_length]
  omega

theorem fold_encode_length (input : List Bool) :
    (bitEncode (input.foldl step initial)).length ≤ 6 * input.length + 7 := by
  rw [state_encode_length]
  have h := weight_fold input initial
  simp only [weight, initial, List.length_nil, Nat.zero_add] at h ⊢
  omega

end PNPResearch.RawDelimiterParser

#print axioms PNPResearch.RawDelimiterParser.totalUndelimit_spec
#print axioms PNPResearch.RawDelimiterParser.fold_encode_length
