import OMAStatements.S_mo_443489
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Left to Solve: mo-443489 — Techniques for solving linear inequalities

Source: https://mathoverflow.net/questions/443489
Catalogue: https://lefttosolve.com/p/mo-443489

We prove a necessary and sufficient feasibility criterion for every finite
system of the original strict inequalities, allowing both directions and
requiring the three indices in each constraint to be distinct.

The general result is Gordan's theorem of alternatives, derived here from
Mathlib's geometric Hahn–Banach separation theorem. A system is feasible
if and only if its coefficient vectors have no nonzero nonnegative linear
dependence. This proves the converse of the obstruction in the question.

Verified with Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.
-/

open scoped BigOperators

namespace OMA.S_mo_443489

theorem strict_separator_iff {n : ℕ} (s : Finset (Fin n → ℝ)) :
    (∃ x : Fin n → ℝ, ∀ a ∈ s, ∑ j, a j * x j < 0) ↔
      (0 : Fin n → ℝ) ∉ convexHull ℝ (s : Set (Fin n → ℝ)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩ hzero
    let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun a => ∑ j, a j * x j
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
    have hs : (s : Set (Fin n → ℝ)) ⊆ {a | f a < 0} := by
      intro a ha
      exact hx a ha
    have hh := convexHull_min hs (convex_halfSpace_lt f.isLinear 0)
    have hz := hh hzero
    change f 0 < 0 at hz
    rw [map_zero] at hz
    exact (lt_irrefl (0 : ℝ)) hz
  · intro hzero
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (s : Set (Fin n → ℝ)))
      (s.finite_toSet.isClosed_convexHull ℝ) hzero
    refine ⟨fun j => f (fun k => if j = k then 1 else 0), ?_⟩
    intro a ha
    have ha' : a ∈ convexHull ℝ (s : Set (Fin n → ℝ)) :=
      subset_convexHull ℝ (s : Set (Fin n → ℝ)) ha
    have hlt : f a < 0 := by
      simpa using (hf a ha').trans hu
    have heq : f a = ∑ j, a j * f (fun k => if j = k then 1 else 0) :=
      LinearMap.pi_apply_eq_sum_univ f.toLinearMap a
    rwa [← heq]


/-- A finite set has no nonzero nonnegative linear dependence exactly when its
convex hull avoids the origin. The weights need not be normalized. -/
theorem zero_not_mem_convexHull_iff_no_nonnegative_dependence
    {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E) :
    (0 : E) ∉ convexHull ℝ (s : Set E) ↔
      ∀ w : E → ℝ, (∀ a ∈ s, 0 ≤ w a) →
        (∑ a ∈ s, w a • a) = 0 → ∀ a ∈ s, w a = 0 := by
  classical
  constructor
  · intro h w hw hzero
    by_cases hsum : (∑ a ∈ s, w a) = 0
    · exact (Finset.sum_eq_zero_iff_of_nonneg hw).1 hsum
    · exfalso
      apply h
      refine Finset.mem_convexHull'.2 ⟨fun a => (∑ b ∈ s, w b)⁻¹ * w a, ?_, ?_, ?_⟩
      · intro a ha
        exact mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg hw)) (hw a ha)
      · rw [← Finset.mul_sum, inv_mul_cancel₀ hsum]
      · simp only [mul_smul, ← Finset.smul_sum, hzero, smul_zero]
  · intro h hz
    obtain ⟨w, hw, hsum, hzero⟩ := Finset.mem_convexHull'.1 hz
    have hwzero := h w hw hzero
    have hsumzero : (∑ a ∈ s, w a) = 0 := Finset.sum_eq_zero hwzero
    exact zero_ne_one (hsumzero.symm.trans hsum)

/-- Gordan's obstruction may be stated using arbitrary nonnegative weights:
some weight is nonzero and the weighted vector sum vanishes. -/
theorem zero_not_mem_convexHull_iff_no_nontrivial_weights
    {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E) :
    (0 : E) ∉ convexHull ℝ (s : Set E) ↔
      ¬ ∃ w : E → ℝ, (∀ a ∈ s, 0 ≤ w a) ∧
        (∃ a ∈ s, w a ≠ 0) ∧ (∑ a ∈ s, w a • a) = 0 := by
  rw [zero_not_mem_convexHull_iff_no_nonnegative_dependence]
  constructor
  · rintro h ⟨w, hw, ⟨a, ha, hwa⟩, hzero⟩
    exact hwa (h w hw hzero a ha)
  · intro h w hw hzero a ha
    by_contra hwa
    exact h ⟨w, hw, ⟨a, ha, hwa⟩, hzero⟩


/-- The strict homogeneous theorem of alternatives (Gordan's theorem). -/
theorem strict_linear_alternative {n : ℕ} (s : Finset (Fin n → ℝ)) :
    (∃ x : Fin n → ℝ, ∀ a ∈ s, ∑ j, a j * x j < 0) ↔
      ¬ ∃ w : (Fin n → ℝ) → ℝ, (∀ a ∈ s, 0 ≤ w a) ∧
        (∃ a ∈ s, w a ≠ 0) ∧ (∑ a ∈ s, w a • a) = 0 :=
  (strict_separator_iff s).trans
    (zero_not_mem_convexHull_iff_no_nontrivial_weights s)


theorem TripleConstraint.row_dot {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) :
    (∑ l, c.row l * x l) =
      (if c.greater then -1 else 1) * (2 * x c.i - x c.j - x c.k) := by
  simp only [TripleConstraint.row, mul_assoc, sub_mul, ite_mul, zero_mul]
  simp

theorem TripleConstraint.holds_iff {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) :
    c.Holds x ↔ (∑ l, c.row l * x l) < 0 := by
  rw [c.row_dot]
  unfold TripleConstraint.Holds
  cases c.greater <;> simp <;> constructor <;> intro h <;> linarith

/-- The full feasibility criterion for the original MathOverflow question:
there is a real solution precisely when there is no nonzero nonnegative
linear combination of the coefficient rows equal to zero. -/
theorem solution {n : ℕ} (constraints : Finset (TripleConstraint n)) :
    (∃ x : Fin n → ℝ, ∀ c ∈ constraints, c.Holds x) ↔
      ¬ ∃ w : (Fin n → ℝ) → ℝ,
        (∀ a ∈ coefficientRows constraints, 0 ≤ w a) ∧
        (∃ a ∈ coefficientRows constraints, w a ≠ 0) ∧
        (∑ a ∈ coefficientRows constraints, w a • a) = 0 := by
  classical
  have hrows :
      (∃ x : Fin n → ℝ, ∀ c ∈ constraints, c.Holds x) ↔
        (∃ x : Fin n → ℝ,
          ∀ a ∈ coefficientRows constraints, ∑ j, a j * x j < 0) := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro a ha
      simp only [coefficientRows, Finset.mem_image] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      exact (c.holds_iff x).1 (hx c hc)
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro c hc
      apply (c.holds_iff x).2
      apply hx c.row
      simp only [coefficientRows, Finset.mem_image]
      exact ⟨c, hc, rfl⟩
  exact hrows.trans (strict_linear_alternative (coefficientRows constraints))

/-- The third example in the source is infeasible: adding the three
strict inequalities would give a number strictly less than itself. -/
theorem three_cycle_impossible :
    ¬ ∃ x₁ x₂ x₃ : ℝ,
      2 * x₁ < x₂ + x₃ ∧
      2 * x₂ < x₁ + x₃ ∧
      2 * x₃ < x₁ + x₂ := by
  rintro ⟨x₁, x₂, x₃, h₁, h₂, h₃⟩
  linarith

end OMA.S_mo_443489


/-- Exact catalogue target, using the statement only for its type. -/
theorem OMA.solution : type_of% @OMA.S_mo_443489.main := by
  intro n constraints
  exact OMA.S_mo_443489.solution constraints
