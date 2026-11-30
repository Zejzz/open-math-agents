import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# MO 511647: the general matrix-power conjecture

Source: https://mathoverflow.net/questions/511647
Credit: @Zejzz

This states the second boxed conjecture in the source, A_n^n = I, for every
odd n for which its displayed block construction is defined. The construction
uses n-1 column blocks, starting with a block of length 3, and therefore
requires n >= 2; together with oddness this gives n >= 3.

Rows and columns use upper-triangular pair indices (i,j), in the order
j(j+1)/2+i. There are n(n+1)/2 indices. Thus the first column block comprises
(0,0),(0,1),(1,1), and block j >= 2 comprises (0,j),...,(j,j).
The explicit entry cases below reproduce all the source's C, R and p blocks.
The source's separate characteristic-polynomial conjecture is not asserted here.
-/

namespace OMA.S_mo_511647

/-- Upper-triangular indices, ordered in the source by `j * (j + 1) / 2 + i`.
Thus the order begins `(0,0),(0,1),(1,1),(0,2),(1,2),(2,2),...`. -/
abbrev Index (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- The integer matrix in MO 511647, with triangular pair indices.
The source's block construction begins at `n = 2`; at `n = 1` we use
the natural one-dimensional extension `[1]`.

For rows with second index below `n-1`, these are the blocks `C₁,...,Cₙ₋₁`.
The remaining rows are exactly the source's `Rᵢ` and final row `p`. -/
def A (n : ℕ) : Matrix (Index n) (Index n) ℤ := fun p q =>
  if n ≤ 1 then if p = q then 1 else 0
  else if p.1.2.val + 1 < n then
    if p.1.1.val = 0 then
      if p.1.2.val = 0 then
        if q.1.2.val ≤ 1 then 1 else 0
      else
        if q.1.2.val = p.1.2.val + 1 ∧ q.1.1.val ≤ 1 then 1 else 0
    else
      if q.1.1.val = p.1.1.val + 1 ∧ q.1.2.val = p.1.2.val + 1 then 1 else 0
  else if p.1.1.val = 0 then
    if q.1.1.val = 1 ∧ q.1.2.val = 1 then -2
    else if 1 ≤ q.1.2.val ∧ q.1.1.val ≤ 1 then -1 else 0
  else if p.1.1.val + 1 < n then
    if q.1.1.val = p.1.1.val + 1 ∧ q.1.2.val = p.1.1.val + 1 then -2
    else if 1 ≤ q.1.1.val ∧
        (q.1.1.val = p.1.1.val + 1 ∨ q.1.2.val = p.1.1.val + 1) then -1 else 0
  else if q.1.1.val = 0 then 0 else 1


/-- The matrix-power assertion for every odd parameter in the block construction. -/
theorem main : ∀ n : ℕ, 3 ≤ n → Odd n → A n ^ n = 1 := by
  sorry

end OMA.S_mo_511647
