import PNPResearch.RawDelimiterSemantics
import PNPResearch.PolyTimePrimitives

/-!
# Polynomial-time total raw delimiter parsing

Developed for @Zejzz with ChatGPT, 30 November 2026. Apache License 2.0.
The machine combinators are reused from the attributed `PolyTimePrimitives`
module. This file instantiates them for the actual raw delimiter parser,
including malformed inputs. No custom complexity predicate is introduced.
-/

namespace PNPResearch.RawDelimiterParser

open BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof

theorem isPolyTime_step : IsPolyTime (fun p : ParseState × Bool => step p.1 p.2) := by
  have hs : IsPolyTime (fun p : ParseState × Bool => p.1) := isPolyTime_fst
  have hbit : IsPolyTime (fun p : ParseState × Bool => p.2) := isPolyTime_snd
  have hdone := isPolyTime_comp hs isPolyTime_fst
  have hbody := isPolyTime_comp hs isPolyTime_snd
  have hpend := isPolyTime_comp hbody isPolyTime_fst
  have hlists := isPolyTime_comp hbody isPolyTime_snd
  have hpay := isPolyTime_comp hlists isPolyTime_fst
  have hrest := isPolyTime_comp hlists isPolyTime_snd
  have hsingle := isPolyTime_comp hbit isPolyTime_singleton
  have hpayAdd := isPolyTime_comp (isPolyTime_pair hpay hsingle) isPolyTime_append
  have hrestAdd := isPolyTime_comp (isPolyTime_pair hrest hsingle) isPolyTime_append
  have hdoneCase := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hpay hrestAdd))
  have hpendCase := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_pair hpayAdd hrest))
  have htrueCase := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair (isPolyTime_const true) hlists)
  have hfalseCase := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair (isPolyTime_const false) hlists)
  exact isPolyTime_ite hdone hdoneCase
    (isPolyTime_ite hpend hpendCase (isPolyTime_ite hbit htrueCase hfalseCase))

theorem isPolyTime_finish : IsPolyTime finish := by
  have hdone : IsPolyTime (fun s : ParseState => s.1) := isPolyTime_fst
  have hlists : IsPolyTime (fun s : ParseState => s.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  exact isPolyTime_ite hdone (isPolyTime_pair (isPolyTime_const true) hlists)
    (isPolyTime_const (false, (([] : List Bool), ([] : List Bool))))

theorem isPolyTime_run : IsPolyTime (fun input : List Bool => input.foldl step initial) := by
  have hstepCtx : IsPolyTime (fun p : (Bool × ParseState) × Bool => step p.1.2 p.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_step
  have hfold : IsPolyTime
      (fun p : Bool × List Bool => p.2.foldl step initial) := by
    refine isPolyTime_foldlCtx
      (init := fun _ : Bool => initial)
      (step := fun p : (Bool × ParseState) × Bool => step p.1.2 p.2)
      (isPolyTime_const initial) hstepCtx
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) ?_
    intro a done rem
    have hlen : (bitEncode (a, done ++ rem)).length =
        3 + 3 * (done.length + rem.length) := by
      change (delimit [a] ++ bitEncode (done ++ rem)).length = _
      rw [List.length_append, length_delimit, boolList_encode_length, List.length_append]
      simp
    have h := fold_encode_length done
    change (bitEncode (done.foldl step initial)).length ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hlen]
    omega
  simpa only [id_eq] using isPolyTime_comp
    (isPolyTime_pair (isPolyTime_const false) (isPolyTime_id (α := List Bool))) hfold

theorem isPolyTime_totalUndelimit : IsPolyTime totalUndelimit := by
  change IsPolyTime (fun input : List Bool => finish (input.foldl step initial))
  exact isPolyTime_comp (f := fun input : List Bool => input.foldl step initial)
    (g := finish) isPolyTime_run isPolyTime_finish

/-- Total polynomial-time parsing for every raw bitstring, including rejection.
The Boolean tag represents the Option result without adding an Option encoding. -/
theorem isPolyTime_undelimit :
    IsPolyTime (fun input : List Bool =>
      match undelimit input with
      | none => (false, (([] : List Bool), ([] : List Bool)))
      | some p => (true, p)) := by
  have h : (fun input : List Bool =>
      match undelimit input with
      | none => (false, (([] : List Bool), ([] : List Bool)))
      | some p => (true, p)) = totalUndelimit := by
    funext input
    exact (totalUndelimit_spec input).symm
  exact (congrArg (fun f : List Bool → Bool × (List Bool × List Bool) =>
    IsPolyTime f) h).mpr isPolyTime_totalUndelimit

end PNPResearch.RawDelimiterParser

#print axioms PNPResearch.RawDelimiterParser.isPolyTime_step
#print axioms PNPResearch.RawDelimiterParser.isPolyTime_run
#print axioms PNPResearch.RawDelimiterParser.isPolyTime_totalUndelimit
#print axioms PNPResearch.RawDelimiterParser.isPolyTime_undelimit
