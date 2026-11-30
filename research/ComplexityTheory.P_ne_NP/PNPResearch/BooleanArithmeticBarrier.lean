import Mathlib

/-!
# A precise obstruction to a Boolean-to-arithmetic shortcut

This file proves finite polynomial identities. It proves neither P ≠ NP nor an
arithmetic-circuit lower bound. The parameter `R` can itself be a multivariate
polynomial ring, so the coefficient identities hold for formal indeterminates.

For a family of sets of size d, take its Boolean interpolation polynomial and
scale every coordinate by t. Its coefficient of t^d is the family's generating
polynomial. At Boolean inputs and t=1 it is exactly the membership indicator.

The permutation-matrix specialization extracts Mathlib's actual permanent.
Membership of a Boolean matrix in the set of permutation matrices is elementary
to decide; constructing its exact multilinear polynomial is a different task.
No computational-complexity claim is formalized here.
-/

namespace BooleanArithmeticBarrier

noncomputable section

open scoped BigOperators
open Polynomial

variable {E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

/-- A Boolean interpolation basis polynomial, with all coordinates scaled by t. -/
def scaledAtom (S : Finset E) (w : E → R) : R[X] :=
  (∏ e ∈ S, C (w e) * X) *
    ∏ e ∈ Finset.univ \ S, (1 - C (w e) * X)

/-- The scaled Boolean interpolation polynomial of membership in a finite family. -/
def scaledExtension (family : Finset (Finset E)) (w : E → R) : R[X] :=
  ∑ S ∈ family, scaledAtom S w

lemma scaledAtom_factor (S : Finset E) (w : E → R) :
    scaledAtom S w = C (∏ e ∈ S, w e) *
      (X ^ S.card * ∏ e ∈ Finset.univ \ S, (1 - C (w e) * X)) := by
  unfold scaledAtom
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, map_prod]
  ring

lemma complementProduct_coeff_zero (S : Finset E) (w : E → R) :
    (∏ e ∈ Finset.univ \ S, (1 - C (w e) * X) : R[X]).coeff 0 = 1 := by
  change constantCoeff (∏ e ∈ Finset.univ \ S, (1 - C (w e) * X)) = 1
  simp

theorem scaledAtom_coeff_card (S : Finset E) (w : E → R) :
    (scaledAtom S w).coeff S.card = ∏ e ∈ S, w e := by
  rw [scaledAtom_factor, coeff_C_mul]
  have shift := coeff_X_pow_mul
    (∏ e ∈ Finset.univ \ S, (1 - C (w e) * X) : R[X]) S.card 0
  simp only [zero_add] at shift
  rw [shift, complementProduct_coeff_zero, mul_one]

theorem scaledAtom_coeff_lt (S : Finset E) (w : E → R) {k : ℕ}
    (hk : k < S.card) : (scaledAtom S w).coeff k = 0 := by
  rw [scaledAtom_factor, coeff_C_mul, coeff_X_pow_mul']
  simp [Nat.not_le_of_gt hk]

/-- The first potentially nonzero homogeneous component of a fixed-weight indicator. -/
theorem fixedWeight_coefficient (family : Finset (Finset E)) (w : E → R)
    (d : ℕ) (weight : ∀ S ∈ family, S.card = d) :
    (scaledExtension family w).coeff d = ∑ S ∈ family, ∏ e ∈ S, w e := by
  unfold scaledExtension
  simp only [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← weight S hS]
  exact scaledAtom_coeff_card S w

theorem fixedWeight_lower_coefficients (family : Finset (Finset E)) (w : E → R)
    (d : ℕ) (weight : ∀ S ∈ family, S.card = d) {k : ℕ} (hk : k < d) :
    (scaledExtension family w).coeff k = 0 := by
  unfold scaledExtension
  simp only [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro S hS
  apply scaledAtom_coeff_lt
  simpa [weight S hS] using hk

/-- A subset written as a zero-one point over any commutative ring. -/
def boolPoint (A : Finset E) : E → R := fun e => if e ∈ A then 1 else 0

theorem scaledAtom_eval_bool (S A : Finset E) :
    (scaledAtom S (boolPoint A : E → R)).eval 1 = if S = A then 1 else 0 := by
  classical
  simp only [scaledAtom, eval_mul, eval_prod, eval_sub, eval_one, eval_C, eval_X, mul_one]
  by_cases h : S = A
  · subst S
    have selected : (∏ e ∈ A, boolPoint A e : R) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      simp [boolPoint, he]
    have absent : (∏ e ∈ Finset.univ \ A, (1 - boolPoint A e) : R) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at he
      simp [boolPoint, he]
    simp [selected, absent]
  · rw [if_neg h]
    by_cases hsub : S ⊆ A
    · have hnot : ¬ A ⊆ S := fun hAS => h (Finset.Subset.antisymm hsub hAS)
      obtain ⟨e, heA, heS⟩ := Finset.not_subset.mp hnot
      have zero : (∏ e ∈ Finset.univ \ S, (1 - boolPoint A e) : R) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heS⟩)
        simp [boolPoint, heA]
      rw [zero, mul_zero]
    · obtain ⟨e, heS, heA⟩ := Finset.not_subset.mp hsub
      have zero : (∏ e ∈ S, boolPoint A e : R) = 0 := by
        apply Finset.prod_eq_zero heS
        simp [boolPoint, heA]
      rw [zero, zero_mul]

/-- The interpolation polynomial agrees exactly with the Boolean predicate. -/
theorem scaledExtension_eval_bool (family : Finset (Finset E)) (A : Finset E) :
    (scaledExtension family (boolPoint A : E → R)).eval 1 =
      if A ∈ family then 1 else 0 := by
  classical
  simp [scaledExtension, eval_finsetSum, scaledAtom_eval_bool]

/-- The n positions occupied by ones in a permutation matrix. -/
def permutationEdges (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i => (σ i, i)

theorem permutationEdges_card (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutationEdges n σ).card = n := by
  unfold permutationEdges
  rw [Finset.card_image_of_injective]
  · exact Fintype.card_fin n
  · intro i j h
    exact congrArg Prod.snd h

theorem permutationEdges_injective (n : ℕ) :
    Function.Injective (permutationEdges n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : (σ i, i) ∈ permutationEdges n σ := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [h] at hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hji : j = i := congrArg Prod.snd hj
  subst j
  exact (congrArg Prod.fst hj).symm

def permutationFamily (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  Finset.univ.image (permutationEdges n)

theorem permutationFamily_weight (n : ℕ) :
    ∀ S ∈ permutationFamily n, S.card = n := by
  intro S hS
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hS
  exact permutationEdges_card n σ

/-- A Boolean matrix has exactly one selected entry in each row and column. -/
def rowColumnCondition (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop :=
  (∀ i, ∃! j, (j, i) ∈ A) ∧ (∀ j, ∃! i, (j, i) ∈ A)

/-- The family can be recognized by checking row and column occupancies. -/
theorem mem_permutationFamily_iff (n : ℕ) (A : Finset (Fin n × Fin n)) :
    A ∈ permutationFamily n ↔ rowColumnCondition n A := by
  classical
  constructor
  · intro hA
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hA
    constructor
    · intro i
      refine ⟨σ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      intro j hj
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
      have hki : k = i := congrArg Prod.snd hk
      subst k
      exact (congrArg Prod.fst hk).symm
    · intro j
      refine ⟨σ.symm j, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        exact ⟨σ.symm j, Finset.mem_univ _, by simp⟩
      · intro i hi
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hi
        have hki : k = i := congrArg Prod.snd hk
        subst k
        apply σ.injective
        simpa using congrArg Prod.fst hk
  · rintro ⟨hcol, hrow⟩
    let f : Fin n → Fin n := fun i => Classical.choose (hcol i)
    have hf (i : Fin n) : (f i, i) ∈ A := (Classical.choose_spec (hcol i)).1
    have hunique (i j : Fin n) (hji : (j, i) ∈ A) : j = f i :=
      (Classical.choose_spec (hcol i)).2 j hji
    have hinj : Function.Injective f := by
      intro i j hij
      obtain ⟨k, _, hk⟩ := hrow (f i)
      have hi : i = k := hk i (hf i)
      have hj : j = k := hk j (by rw [hij]; exact hf j)
      exact hi.trans hj.symm
    have hsurj : Function.Surjective f := by
      intro j
      obtain ⟨i, hi, _⟩ := hrow j
      exact ⟨i, (hunique i j hi).symm⟩
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hinj, hsurj⟩
    apply Finset.mem_image.mpr
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hf i
    · intro hp
      apply Finset.mem_image.mpr
      refine ⟨p.2, Finset.mem_univ _, ?_⟩
      have hfirst : f p.2 = p.1 := (hunique p.2 p.1 hp).symm
      exact Prod.ext hfirst rfl

open scoped Classical in
/-- Evaluation is precisely the elementary row/column Boolean predicate. -/
theorem permutationIndicator_eval_bool (n : ℕ) (A : Finset (Fin n × Fin n)) :
    (scaledExtension (permutationFamily n)
      (boolPoint A : (Fin n × Fin n) → R)).eval 1 =
      if rowColumnCondition n A then 1 else 0 := by
  classical
  simpa only [mem_permutationFamily_iff] using
    (scaledExtension_eval_bool (R := R) (permutationFamily n) A)

/-- Extracting the degree-n coefficient gives the actual matrix permanent. -/
theorem permutationIndicator_coefficient_permanent (n : ℕ) (w : Matrix (Fin n) (Fin n) R) :
    (scaledExtension (permutationFamily n) (fun e => w e.1 e.2)).coeff n =
      Matrix.permanent w := by
  rw [fixedWeight_coefficient _ _ n (permutationFamily_weight n)]
  unfold permutationFamily Matrix.permanent
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro σ _
    unfold permutationEdges
    rw [Finset.prod_image]
    intro i _ j _ hij
    exact congrArg Prod.snd hij
  · intro σ _ τ _ h
    exact permutationEdges_injective n h

/-- The scaled extension with formal, independent matrix-entry indeterminates. -/
def symbolicPermutationExtension (n : ℕ) :
    Polynomial (MvPolynomial (Fin n × Fin n) R) :=
  scaledExtension (permutationFamily n) MvPolynomial.X

/-- This is equality of formal polynomials, not just equality on Boolean inputs. -/
theorem symbolic_permanent_coefficient (n : ℕ) :
    (symbolicPermutationExtension (R := R) n).coeff n =
      Matrix.permanent (fun i j : Fin n =>
        (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) R)) := by
  simpa only [symbolicPermutationExtension, Prod.mk.eta] using
    (permutationIndicator_coefficient_permanent
      (R := MvPolynomial (Fin n × Fin n) R) n
      (fun i j => MvPolynomial.X (i, j)))

end

end BooleanArithmeticBarrier

#print axioms BooleanArithmeticBarrier.fixedWeight_coefficient
#print axioms BooleanArithmeticBarrier.fixedWeight_lower_coefficients
#print axioms BooleanArithmeticBarrier.scaledExtension_eval_bool
#print axioms BooleanArithmeticBarrier.permutationIndicator_coefficient_permanent
#print axioms BooleanArithmeticBarrier.mem_permutationFamily_iff
#print axioms BooleanArithmeticBarrier.permutationIndicator_eval_bool
#print axioms BooleanArithmeticBarrier.symbolic_permanent_coefficient
