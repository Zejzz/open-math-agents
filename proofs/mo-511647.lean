import OMAStatements.S_mo_511647
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# General proof of the matrix-power conjecture in MO 511647

Source: https://mathoverflow.net/questions/511647
Credit: @Zejzz

The explicitly defined source matrix is the symmetric-square action of T.
Cumulative coordinates conjugate T to a cyclic permutation. Thus T^n = I,
and functoriality of the symmetric-square action gives A_n^n = I.

The proof also establishes the dimension of the source matrix and proves
the power identity for even n and the documented small-parameter extensions.
-/

namespace OMA.MO511647Proof

open OMA.S_mo_511647

def T (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if i.val = 0 then
    if j.val = 0 ∨ j.val = 1 then 1 else 0
  else if i.val + 1 < n then
    if j.val = i.val + 1 then 1 else 0
  else if j.val = 0 then 0 else -1

/-- The action of `M` on coordinates `Xᵢᵢ, 2Xᵢⱼ` of a symmetric matrix,
under the operation `X ↦ M X Mᵀ`. -/
def squareRep {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Index n) (Index n) ℚ := fun p q =>
  if p.1.1 = p.1.2 then
    if q.1.1 = q.1.2 then M p.1.1 q.1.1 * M p.1.1 q.1.1
    else M p.1.1 q.1.1 * M p.1.1 q.1.2
  else
    if q.1.1 = q.1.2 then 2 * M p.1.1 q.1.1 * M p.1.2 q.1.1
    else M p.1.1 q.1.1 * M p.1.2 q.1.2 + M p.1.1 q.1.2 * M p.1.2 q.1.1

def indexEquivLt (n : ℕ) :
    Index n ≃ {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} where
  toFun p := ⟨(p.1.1.castSucc, p.1.2.succ), by
    have h := p.2
    simp only [Fin.le_def] at h
    exact Nat.lt_succ_of_le h⟩
  invFun p := ⟨(⟨p.1.1.val, by have := p.2; have := p.1.2.isLt; omega⟩,
    ⟨p.1.2.val - 1, by have := p.2; have := p.1.2.isLt; omega⟩), by
      have := p.2
      simp only [Fin.lt_def] at this
      show p.1.1.val ≤ p.1.2.val - 1
      omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · have := p.2
      simp only [Fin.lt_def] at this
      change p.1.2.val - 1 + 1 = p.1.2.val
      omega

theorem card_index (n : ℕ) : Fintype.card (Index n) = n * (n + 1) / 2 := by
  rw [Fintype.card_congr (indexEquivLt n), Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

open scoped BigOperators

/-- Cumulative sums of a column vector. -/
def U (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => if j ≤ i then 1 else 0

/-- The cyclic shift of the cumulative coordinates. -/
def P (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := (finRotate n).permMatrix ℚ

theorem U_det (n : ℕ) : (U n).det = 1 := by
  have h : (U n).IsLowerTriangular := by
    intro i j hij
    exact if_neg (not_le_of_gt hij)
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [U]

theorem U_isUnit (n : ℕ) : IsUnit (U n) := by
  rw [Matrix.isUnit_iff_isUnit_det, U_det]
  exact isUnit_one

private theorem T_column (n : ℕ) (i j : Fin (n + 1)) :
    T (n + 1) i j =
      if j = 0 then (if i = 0 then 1 else 0)
      else (if i = j - 1 then 1 else 0) - (if i = Fin.last n then 1 else 0) := by
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0
    · subst i; simp [T]
    · have hi' : i.val ≠ 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hi
      simp [T, hi, hi']
  · have hj' : j.val ≠ 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hj
    have predval : (j - 1).val = j.val - 1 := Fin.val_sub_one_of_ne_zero hj
    have prediff : i = j - 1 ↔ i.val + 1 = j.val := by
      rw [Fin.ext_iff, predval]
      omega
    have lastiff : i = Fin.last n ↔ i.val + 1 = n + 1 := by
      simp only [Fin.ext_iff, Fin.val_last]
      omega
    simp only [T, if_neg hj, prediff, lastiff]
    split_ifs <;> norm_num at * <;>
      (try simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at *) <;> omega

theorem prefix_conjugacy (n : ℕ) : U n * T n = P n * U n := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i j
    have left : (U (n+1) * T (n+1)) i j =
        if j = 0 then U (n+1) i 0
        else U (n+1) i (j-1) - U (n+1) i (Fin.last n) := by
      simp only [Matrix.mul_apply, T_column]
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, mul_sub, mul_ite, Finset.sum_sub_distrib]
    have right : (P (n+1) * U (n+1)) i j = U (n+1) (finRotate (n+1) i) j := by
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
    rw [left, right]
    by_cases hj : j = 0
    · simp [hj, U]
    · rw [if_neg hj]
      by_cases hi : i = Fin.last n
      · subst i
        simp [U, hj, Fin.le_last]
      · have hrot := coe_finRotate_of_ne_last hi
        have hpred := Fin.val_sub_one_of_ne_zero hj
        have hjpos : 0 < j.val := by
          have hne : j.val ≠ 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hj
          omega
        have hlast : ¬ Fin.last n ≤ i := by
          simp only [Fin.le_def, Fin.val_last]
          have hine : i.val ≠ n := by simpa only [Fin.ext_iff, Fin.val_last] using hi
          omega
        have hle : j - 1 ≤ i ↔ j ≤ finRotate (n+1) i := by
          simp only [Fin.le_def, hpred, hrot]
          omega
        simp [U, hlast, hle]

open Fin.NatCast in
private theorem rotate_pow_apply (n k : ℕ) (i : Fin (n+1)) :
    (finRotate (n+1) ^ k) i = i + (k : Fin (n+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih]
    simp [Nat.cast_add, add_assoc]

theorem P_pow_card (n : ℕ) : P n ^ n = 1 := by
  have hp (k : ℕ) : P n ^ k = (finRotate n ^ k).permMatrix ℚ := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ, ih, P, ← Matrix.permMatrix_mul, ← pow_succ']
  rw [hp]
  have hn : finRotate n ^ n = 1 := by
    cases n with
    | zero => simp
    | succ n =>
      ext i
      rw [rotate_pow_apply]
      simp
  simp [hn]

theorem T_pow_card (n : ℕ) : T n ^ n = 1 := by
  have hp (k : ℕ) : U n * T n ^ k = P n ^ k * U n := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        U n * T n ^ (k+1) = (U n * T n ^ k) * T n := by rw [pow_succ, Matrix.mul_assoc]
        _ = (P n ^ k * U n) * T n := by rw [ih]
        _ = P n ^ k * (U n * T n) := Matrix.mul_assoc _ _ _
        _ = P n ^ k * (P n * U n) := by rw [prefix_conjugacy]
        _ = P n ^ (k+1) * U n := by rw [pow_succ, Matrix.mul_assoc]
  have h := hp n
  rw [P_pow_card, one_mul] at h
  obtain ⟨inst⟩ := (U_isUnit n).nonempty_invertible
  apply Matrix.mul_right_injective_of_invertible (U n)
  simpa using h

noncomputable section

open Matrix

variable {n : ℕ}

/-- The symmetric matrix representing one triangular coordinate. -/
def symBasis (q : Index n) : Matrix (Fin n) (Fin n) ℚ :=
  (1 / 2 : ℚ) • (Matrix.single q.1.1 q.1.2 1 + Matrix.single q.1.2 q.1.1 1)

/-- Recover diagonal entries and twice the strictly upper-triangular entries. -/
def decode : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] (Index n → ℚ) where
  toFun X p := (if p.1.1 = p.1.2 then 1 else 2) * X p.1.1 p.1.2
  map_add' X Y := by ext p; simp [mul_add]
  map_smul' c X := by ext p; simp [mul_left_comm]

lemma decode_symBasis (q : Index n) : decode (symBasis q) = Pi.single q 1 := by
  ext p
  by_cases hpq : p = q
  · subst p
    by_cases hq : q.1.1 = q.1.2
    · norm_num [decode, symBasis, Matrix.single_apply, hq]
    · simp [decode, symBasis, hq, Ne.symm hq]
  · have hstraight : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
      intro h
      apply hpq
      exact Subtype.ext (Prod.ext h.1.symm h.2.symm)
    have hreverse : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
      intro h
      have hp := p.2
      have hq := q.2
      have heq : p.1.1 = p.1.2 := le_antisymm hp (by simpa [h.1, h.2] using hq)
      apply hpq
      apply Subtype.ext
      apply Prod.ext
      · exact heq.trans h.2.symm
      · exact heq.symm.trans h.1.symm
    simp [decode, symBasis, hstraight, hreverse, hpq]

/-- Expand triangular coordinates as a symmetric matrix. -/
def encode : (Index n → ℚ) →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ where
  toFun v := ∑ q, v q • symBasis q
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

@[simp] lemma encode_single (q : Index n) : encode (Pi.single q 1) = symBasis q := by
  simp [encode, Pi.single_apply]

@[simp] lemma decode_encode (v : Index n → ℚ) : decode (encode v) = v := by
  change decode (∑ q, v q • symBasis q) = v
  rw [map_sum]
  simp only [map_smul, decode_symBasis]
  ext p
  simp [Pi.single_apply]

lemma symBasis_transpose (q : Index n) : (symBasis q)ᵀ = symBasis q := by
  simp [symBasis, Matrix.transpose_add, add_comm]

lemma encode_transpose (v : Index n → ℚ) : (encode v)ᵀ = encode v := by
  simp [encode, Matrix.transpose_sum, Matrix.transpose_smul, symBasis_transpose]

lemma decode_injective_of_symmetric {X Y : Matrix (Fin n) (Fin n) ℚ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (h : decode X = decode Y) : X = Y := by
  have hu (i j : Fin n) (hij : i ≤ j) : X i j = Y i j := by
    have hp := congrFun h (⟨(i,j), hij⟩ : Index n)
    change (if i = j then 1 else 2) * X i j = (if i = j then 1 else 2) * Y i j at hp
    split_ifs at hp <;> linarith
  ext i j
  rcases le_total i j with hij | hji
  · exact hu i j hij
  · have hx := congrFun (congrFun hX i) j
    have hy := congrFun (congrFun hY i) j
    simpa only [Matrix.transpose_apply] using hx.symm.trans ((hu j i hji).trans hy)

@[simp] lemma encode_decode {X : Matrix (Fin n) (Fin n) ℚ} (hX : Xᵀ = X) :
    encode (decode X) = X := by
  apply decode_injective_of_symmetric (encode_transpose _) hX
  exact decode_encode _

/-- Congruence of a symmetric matrix by an arbitrary matrix. -/
def congruence (M : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ where
  toFun X := M * X * Mᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma congruence_symmetric (M : Matrix (Fin n) (Fin n) ℚ)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : Xᵀ = X) : (congruence M X)ᵀ = congruence M X := by
  simp [congruence, Matrix.transpose_mul, hX, Matrix.mul_assoc]

/-- The linear action on independent symmetric-matrix coordinates. -/
def squareLin (M : Matrix (Fin n) (Fin n) ℚ) : (Index n → ℚ) →ₗ[ℚ] (Index n → ℚ) :=
  decode.comp ((congruence M).comp encode)

lemma squareLin_mul (M N : Matrix (Fin n) (Fin n) ℚ) :
    squareLin (M * N) = squareLin M * squareLin N := by
  apply LinearMap.ext
  intro v
  funext p
  simp only [squareLin, LinearMap.comp_apply, Module.End.mul_apply]
  rw [encode_decode (congruence_symmetric N (encode_transpose v))]
  simp [congruence, Matrix.transpose_mul, Matrix.mul_assoc]

lemma squareLin_one : squareLin (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  apply LinearMap.ext
  intro v
  simp [squareLin, congruence]

lemma congruence_single (M : Matrix (Fin n) (Fin n) ℚ)
    (a b i j : Fin n) (c : ℚ) :
    congruence M (Matrix.single a b c) i j = M i a * c * M j b := by
  simp [congruence, Matrix.mul_apply, Matrix.single_apply, ite_and]

lemma squareRep_eq_toMatrix (M : Matrix (Fin n) (Fin n) ℚ) :
    squareRep M = LinearMap.toMatrix' (squareLin M) := by
  ext p q
  simp only [LinearMap.toMatrix'_apply, squareLin, LinearMap.comp_apply, encode_single]
  simp only [symBasis, map_smul, map_add]
  change squareRep M p q =
    (1 / 2 : ℚ) *
      ((if p.1.1 = p.1.2 then 1 else 2) *
          congruence M (Matrix.single q.1.1 q.1.2 1) p.1.1 p.1.2 +
        (if p.1.1 = p.1.2 then 1 else 2) *
          congruence M (Matrix.single q.1.2 q.1.1 1) p.1.1 p.1.2)
  simp only [congruence_single, mul_one]
  unfold squareRep
  split_ifs with hp hq <;> (try simp_all only) <;> ring

lemma squareRep_mul (M N : Matrix (Fin n) (Fin n) ℚ) :
    squareRep (M * N) = squareRep M * squareRep N := by
  simp only [squareRep_eq_toMatrix, squareLin_mul, LinearMap.toMatrix'_mul]

@[simp] lemma squareRep_one : squareRep (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  rw [squareRep_eq_toMatrix, squareLin_one, LinearMap.toMatrix'_one]

lemma squareRep_pow (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    squareRep (M ^ k) = squareRep M ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, squareRep_mul, ih, pow_succ]

lemma squareRep_pow_eq_one (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (h : M ^ k = 1) :
    squareRep M ^ k = 1 := by
  rw [← squareRep_pow, h, squareRep_one]

end

theorem A_map_eq_squareRep (n : ℕ) :
    (A n).map (Int.castRingHom ℚ) = squareRep (T n) := by
  classical
  ext p q
  rcases p with ⟨⟨i,j⟩,hij⟩
  rcases q with ⟨⟨k,l⟩,hkl⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  change i.val ≤ j.val at hij
  change k.val ≤ l.val at hkl
  by_cases hn : n ≤ 1
  · have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    have hk0 : k.val = 0 := by omega
    have hl0 : l.val = 0 := by omega
    simp [Matrix.map_apply, A, squareRep, T, hn, Fin.ext_iff, hi0, hj0, hk0, hl0]
  · by_cases hjlast : j.val + 1 < n
    · have hilast : i.val + 1 < n := by omega
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · have heq : i = j := Fin.ext (by omega)
          simp only [Matrix.map_apply, A, squareRep, T, hn,
            hj0, heq, ↓reduceIte, Fin.ext_iff]
          split_ifs <;> norm_num at * <;> omega
        · have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
          simp only [Matrix.map_apply, A, squareRep, T, hn, hjlast,
            hi0, hj0, hne, ↓reduceIte, Fin.ext_iff]
          split_ifs <;> norm_num at * <;> omega
      · have hj0 : j.val ≠ 0 := by omega
        simp only [Matrix.map_apply, A, squareRep, T, hn, hjlast, hilast,
          hi0, hj0, ↓reduceIte, Fin.ext_iff]
        split_ifs <;> norm_num at * <;> omega
    · have hj0 : j.val ≠ 0 := by omega
      by_cases hi0 : i.val = 0
      · have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
        simp only [Matrix.map_apply, A, squareRep, T, hn, hjlast,
          hi0, hj0, hne, ↓reduceIte, Fin.ext_iff]
        split_ifs <;> norm_num at * <;> omega
      · by_cases hilast : i.val + 1 < n
        · have hne : i ≠ j := by intro h; have := congrArg Fin.val h; omega
          simp only [Matrix.map_apply, A, squareRep, T, hn, hjlast, hilast,
            hi0, hj0, hne, ↓reduceIte, Fin.ext_iff]
          split_ifs <;> norm_num at * <;> omega
        · have heq : i = j := Fin.ext (by omega)
          simp only [Matrix.map_apply, A, squareRep, T, hn, hjlast,
            hj0, heq, ↓reduceIte, Fin.ext_iff]
          split_ifs
          all_goals norm_num at *
          all_goals omega

/-- The matrix-power conjecture holds for every dimension parameter. -/
theorem A_pow_card (n : ℕ) : A n ^ n = 1 := by
  apply Matrix.map_injective (Int.cast_injective (α := ℚ))
  change (A n ^ n).map (Int.castRingHom ℚ) =
    (1 : Matrix (Index n) (Index n) ℤ).map (Int.castRingHom ℚ)
  rw [Matrix.map_pow, A_map_eq_squareRep]
  simpa using squareRep_pow_eq_one (T n) n (T_pow_card n)

/-- The power assertion for every odd parameter where the source blocks are defined. -/
theorem solution : ∀ n : ℕ, 3 ≤ n → Odd n → A n ^ n = 1 := by
  intro n _ _
  exact A_pow_card n

end OMA.MO511647Proof

theorem OMA.solution : type_of% @OMA.S_mo_511647.main := by
  exact OMA.MO511647Proof.solution
