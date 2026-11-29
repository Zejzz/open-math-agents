import OMAReductions.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
The proposed polynomial separation hypothesis fails for the tangent algebraic
curves S = {y = 0} and T = {y = x^2}, with p = 0 and q = x. The compatibility
condition holds at their sole intersection, the origin. A separator would
have derivative zero along the line and derivative one along the parabola,
although both curves have the same tangent vector there.

This refutes the auxiliary separation hypothesis, not the dimension-two
Pierce-Birkhoff theorem.
-/

namespace PierceCore

theorem no_differentiable_separator
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : DifferentiableAt ℝ f ![0, 0])
    (ha : ∀ t : ℝ, 0 ≤ f ![t, 0])
    (hb : ∀ t : ℝ, f ![t, t ^ 2] ≤ t) : False := by
  have hz : f ![0, 0] = 0 := by
    apply le_antisymm
    · simpa using! hb 0
    · exact ha 0
  have hc₁ : HasDerivAt (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) ![1, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using! hasDerivAt_id (0 : ℝ)
    · simpa using! hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc₂ : HasDerivAt (fun t : ℝ => (![t, t ^ 2] : Fin 2 → ℝ)) ![1, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using! hasDerivAt_id (0 : ℝ)
    · simpa using! (hasDerivAt_id (0 : ℝ)).pow 2
  have hd₁ : HasDerivAt (fun t : ℝ => f ![t, 0])
      ((fderiv ℝ f ![0, 0]) ![1, 0]) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt 0 hc₁
  have hd₂ : HasDerivAt (fun t : ℝ => f ![t, t ^ 2])
      ((fderiv ℝ f ![0, 0]) ![1, 0]) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc₂ (by simp)
  have hm₁ : IsLocalMin (fun t : ℝ => f ![t, 0]) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [hz] using ha t
  have hm₂ : IsLocalMax (fun t : ℝ => f ![t, t ^ 2] - t) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa [hz] using sub_nonpos.mpr (hb t)
  have h₁ := hm₁.hasDerivAt_eq_zero hd₁
  have h₂ := hm₂.hasDerivAt_eq_zero (hd₂.sub (hasDerivAt_id (0 : ℝ)))
  linarith

theorem differentiable_eval (p : MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (fun x : Fin 2 → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using! (differentiable_const a : Differentiable ℝ (fun _ : Fin 2 → ℝ => a))
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p i hp => simpa using! hp.mul (differentiable_apply i)

theorem no_polynomial_separator (r : MvPolynomial (Fin 2) ℝ)
    (ha : ∀ t : ℝ, 0 ≤ MvPolynomial.eval ![t, 0] r)
    (hb : ∀ t : ℝ, MvPolynomial.eval ![t, t ^ 2] r ≤ t) : False := by
  exact no_differentiable_separator (fun x => MvPolynomial.eval x r)
    ((differentiable_eval r) _) ha hb

end PierceCore

/- Closed semialgebraic tangent curves for a counterexample to the proposed
major–minor separation hypothesis. -/

namespace PierceWitness

def S : Set (Fin 2 → ℝ) := {x | x 1 = 0}

def T : Set (Fin 2 → ℝ) := {x | x 1 = (x 0) ^ 2}

theorem closed_S : IsClosed S := by
  exact isClosed_eq (continuous_apply 1) continuous_const

theorem closed_T : IsClosed T := by
  exact isClosed_eq (continuous_apply 1) ((continuous_apply 0).pow 2)

theorem semialgebraic_zero (p : MvPolynomial (Fin 2) ℝ) :
    PierceBirkhoff.IsSemiAlgebraic {x | MvPolynomial.eval x p = 0} := by
  classical
  refine ⟨Unit, (fun _ => {p}), (fun _ => ∅), inferInstance, ?_⟩
  ext x
  simp

theorem semialgebraic_S : PierceBirkhoff.IsSemiAlgebraic S := by
  simpa [S] using semialgebraic_zero (MvPolynomial.X 1)

theorem semialgebraic_T : PierceBirkhoff.IsSemiAlgebraic T := by
  have heq : T = {x : Fin 2 → ℝ |
      MvPolynomial.eval x (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = 0} := by
    ext x
    change x 1 = (x 0) ^ 2 ↔
      MvPolynomial.eval x (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = 0
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_X, sub_eq_zero]
  rw [heq]
  exact semialgebraic_zero _

theorem compatible :
    ∀ x : Fin 2 → ℝ, x ∈ S → x ∈ T →
      MvPolynomial.eval x (0 : MvPolynomial (Fin 2) ℝ) ≤
        MvPolynomial.eval x (MvPolynomial.X 0) := by
  intro x hs ht
  have hx1 : x 1 = 0 := hs
  have hsq : (x 0) ^ 2 = 0 := by rw [← ht, hx1]
  have hx0 : x 0 = 0 := (sq_eq_zero_iff).mp hsq
  simp [hx0]

theorem line_mem (t : ℝ) : (![t, 0] : Fin 2 → ℝ) ∈ S := by
  simp [S]

theorem parabola_mem (t : ℝ) : (![t, t ^ 2] : Fin 2 → ℝ) ∈ T := by
  simp [T]

end PierceWitness

/- The two tangent curves satisfy the intersection compatibility condition,
   but any differentiable separator would have incompatible derivatives. -/
theorem OMA.disproof :
    ¬ OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H1 := by
  intro h
  obtain ⟨r, hrS, hrT⟩ :=
    h PierceWitness.S PierceWitness.T 0 (MvPolynomial.X 0)
      PierceWitness.closed_S PierceWitness.closed_T
      PierceWitness.semialgebraic_S PierceWitness.semialgebraic_T
      PierceWitness.compatible
  apply PierceCore.no_polynomial_separator r
  · intro t
    simpa using hrS (![t, 0]) (PierceWitness.line_mem t)
  · intro t
    simpa using hrT (![t, t ^ 2]) (PierceWitness.parabola_mem t)
