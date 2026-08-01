/- Substitution.lean — GL-invariance of the pencil rank and the
   three-slice substitution lemma (Landsberg--Michalek, Prop. 3.1). -/
import OctoRank.Defs

open Matrix

namespace OctoRank

/-- Left multiplication transforms a rank-one matrix covariantly in the
    column factor: `M * (u vᵀ) = (M u) vᵀ`. -/
private lemma mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) : M * vecMulVec u v = vecMulVec (M.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- Transport of a slice-rank witness under left multiplication of both
    pencil slices by a fixed matrix `M`. -/
private lemma isSlicesOfRank_pencil_mul_left {n r : ℕ}
    (M A B : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSlicesOfRank r (pencil A B)) :
    IsSlicesOfRank r (pencil (M * A) (M * B)) := by
  obtain ⟨f, u, v, hfuv⟩ := h
  refine ⟨f, fun s => M.mulVec (u s), v, fun a => ?_⟩
  have key : M * pencil A B a
      = ∑ s, f s a • vecMulVec (M.mulVec (u s)) (v s) := by
    rw [hfuv a, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, mul_vecMulVec]
  rw [← key]
  fin_cases a <;> simp [pencil]

/-- GL-invariance of the pencil rank: multiplying both slices on the left
    by an invertible matrix preserves the rank, normalizing (A, B) to
    (1, A⁻¹B). -/
theorem pencilRank_unit_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) :
    pencilRank A B = pencilRank 1 (A⁻¹ * B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hset : {r | IsSlicesOfRank r (pencil A B)}
      = {r | IsSlicesOfRank r (pencil 1 (A⁻¹ * B))} := by
    ext r
    constructor
    · intro h
      have h' := isSlicesOfRank_pencil_mul_left A⁻¹ A B h
      rwa [Matrix.nonsing_inv_mul A hAdet] at h'
    · intro h
      have h' := isSlicesOfRank_pencil_mul_left A 1 (A⁻¹ * B) h
      rwa [mul_one, ← mul_assoc, Matrix.mul_nonsing_inv A hAdet, one_mul]
        at h'
  unfold pencilRank slicesRank
  rw [hset]

/-- Substitution lemma, 3-slice pivot-0 form (LM Prop. 3.1 special case),
    parametric in n.  Pure linear algebra over any field. -/
theorem substitution_pivot0 {n : ℕ} (S : Fin 3 → Matrix (Fin n) (Fin n) ℝ)
    (h0 : S 0 ≠ 0) {r : ℕ} (h : IsSlicesOfRank r S) (hr : 0 < r) :
    ∃ l₁ l₂ : ℝ, IsSlicesOfRank (r - 1)
      (fun a : Fin 3 => match a with
        | 0 => S 1 - l₁ • S 0 | 1 => S 2 - l₂ • S 0 | 2 => 0) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
    ⟨r - 1, (Nat.succ_pred_eq_of_pos hr).symm⟩
  obtain ⟨f, u, v, hfuv⟩ := h
  -- Pivot index: some s* with f s* 0 ≠ 0 (else the 0-slice equation gives
  -- S 0 = 0, contradicting h0).
  have hex : ∃ s, f s 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (by rw [hfuv 0]; simp [hc])
  obtain ⟨t, ht⟩ := hex
  refine ⟨f t 1 / f t 0, f t 2 / f t 0, ?_⟩
  -- Gaussian elimination on the coefficient rows: for any slice index b
  -- and multiplier l killing the pivot term, the corrected slice is a sum
  -- over the r' = r - 1 non-pivot terms.
  have key : ∀ (b : Fin 3) (l : ℝ), l * f t 0 = f t b →
      S b - l • S 0
        = ∑ s : Fin r',
            (f (t.succAbove s) b - l * f (t.succAbove s) 0) •
              vecMulVec (u (t.succAbove s)) (v (t.succAbove s)) := by
    intro b l hl
    have expand : S b - l • S 0
        = ∑ s, (f s b - l * f s 0) • vecMulVec (u s) (v s) := by
      rw [hfuv b, hfuv 0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [smul_smul, ← sub_smul]
    rw [expand,
      Fin.sum_univ_succAbove
        (fun s => (f s b - l * f s 0) • vecMulVec (u s) (v s)) t,
      hl, sub_self, zero_smul, zero_add]
  have h₁ : (f t 1 / f t 0) * f t 0 = f t 1 := div_mul_cancel₀ _ ht
  have h₂ : (f t 2 / f t 0) * f t 0 = f t 2 := div_mul_cancel₀ _ ht
  simp only [Nat.add_sub_cancel]
  refine ⟨fun s =>
      ![f (t.succAbove s) 1 - (f t 1 / f t 0) * f (t.succAbove s) 0,
        f (t.succAbove s) 2 - (f t 2 / f t 0) * f (t.succAbove s) 0, 0],
    fun s => u (t.succAbove s), fun s => v (t.succAbove s), fun a => ?_⟩
  fin_cases a
  · exact key 1 (f t 1 / f t 0) h₁
  · exact key 2 (f t 2 / f t 0) h₂
  · simp

end OctoRank
