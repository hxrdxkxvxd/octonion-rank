/- Lmat.lean — mechanical lemmas for the quaternion left-multiplication
   matrix `Lmat`: composition, determinant, norm positivity.  Proofs are
   by `ext`, `fin_cases`, and `ring`. -/
import OctoRank.Defs

open Matrix

namespace OctoRank

/-- Composition: left multiplication is multiplicative. -/
theorem Lmat_mul (p q : Fin 4 → ℝ) :
    Lmat p * Lmat q = Lmat (qmul p q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, qmul, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Composition/inverse property: L_q̄ L_q = N(q) I. -/
theorem Lmat_conj_self (q : Fin 4 → ℝ) :
    Lmat (qconj q) * Lmat q = (qN q) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, qconj, qN, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.smul_apply] <;> ring

/-- Determinant: det(Lmat q) = N(q)². -/
theorem det_Lmat (q : Fin 4 → ℝ) : (Lmat q).det = (qN q)^2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Lmat, qN,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succAbove]
  ring

/-- The imaginary part of ū v is nonzero for the peeled pencil, uniformly
    in λ: |Im(ū v)|² = N(u)N(v) − ⟨u,v⟩² as a polynomial identity. -/
theorem pencil_imaginary (l₁ l₂ : ℝ) :
    let u := ![-l₁, 1, 0, 0]  -- i − λ₁
    let v := ![-l₂, 0, 1, 0]  -- j − λ₂
    let m := qmul (qconj u) v
    m 1^2 + m 2^2 + m 3^2 = (l₁^2 + l₂^2 + 1) := by
  show (qmul (qconj ![-l₁, 1, 0, 0]) ![-l₂, 0, 1, 0]) 1 ^ 2 +
       (qmul (qconj ![-l₁, 1, 0, 0]) ![-l₂, 0, 1, 0]) 2 ^ 2 +
       (qmul (qconj ![-l₁, 1, 0, 0]) ![-l₂, 0, 1, 0]) 3 ^ 2 = l₁ ^ 2 + l₂ ^ 2 + 1
  simp [qmul, qconj]
  ring

/-- Helper for the bridge lemma: Lmat is affine in its argument, so
    subtracting a real scalar shifts the real coordinate. -/
private lemma Lmat_sub_real (l : ℝ) :
    Lmat ![0,1,0,0] - l • (1 : Matrix (Fin 4) (Fin 4) ℝ) = Lmat ![-l,1,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, Matrix.smul_apply]

/-- (L_i − λ) is invertible, from positivity of the quaternion norm. -/
theorem Lmat_sub_real_isUnit (l : ℝ) :
    IsUnit (Lmat ![0,1,0,0] - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  rw [Lmat_sub_real, Matrix.isUnit_iff_isUnit_det, det_Lmat, isUnit_iff_ne_zero]
  have h : qN ![-l,1,0,0] = l^2 + 1 := by
    simp [qN]
  rw [h]
  positivity

end OctoRank
