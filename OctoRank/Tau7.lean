/- Tau7.lean — the lower bound R_ℝ(τ) ≥ 7 for the three-slice quaternion
   tensor τ with slices (I, L_i, L_j).  Chain: substitution peels the
   identity slice; the residual pencil (L_i − λ₁, L_j − λ₂) normalizes by
   GL-invariance to (1, C) with C = N(u)⁻¹ • Lmat(ū v); the quaternion
   quadratic gives the minimal polynomial, strict Cauchy--Schwarz the
   negative discriminant; the pencil bound at n = 4 finishes: r ≥ 1 + 6. -/
import OctoRank.Lmat
import OctoRank.Substitution
import OctoRank.Pencil

open Matrix

namespace OctoRank

/-! ### G1 glue: small algebra of Lmat -/

/-- Subtracting a real scalar shifts the real coordinate. -/
lemma Lmat_sub_smul_one (q : Fin 4 → ℝ) (l : ℝ) :
    Lmat q - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      = Lmat ![q 0 - l, q 1, q 2, q 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, Matrix.smul_apply]

/-- Every quaternion satisfies its real quadratic:
    m² − 2 m₀ m + N(m) = 0, at the matrix level. -/
lemma Lmat_quad (m : Fin 4 → ℝ) :
    Lmat m * Lmat m - (2 * m 0) • Lmat m
      + qN m • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lmat, qN, Matrix.smul_apply] <;> ring

/-- The norm is positive off zero; here in the only form the chain needs. -/
lemma qN_pos_of_one (l : ℝ) : (0:ℝ) < qN ![-l, 1, 0, 0] := by
  have h : qN ![-l, 1, 0, 0] = l^2 + 1 := by simp [qN]
  rw [h]; positivity

/-- Inverse of an Lmat with nonzero norm. -/
lemma Lmat_inv_eq (u : Fin 4 → ℝ) (hu : qN u ≠ 0) :
    (Lmat u)⁻¹ = (qN u)⁻¹ • Lmat (qconj u) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Lmat_conj_self, smul_smul, inv_mul_cancel₀ hu, one_smul]

/-! ### Rank plumbing -/

/-- A 3-slice family whose last slice is 0 dominates the 2-slice pencil. -/
lemma pencilRank_le_of_drop_zero {n r : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSlicesOfRank r
      (fun a : Fin 3 => match a with | 0 => A | 1 => B | 2 => 0)) :
    pencilRank A B ≤ r := by
  apply Nat.sInf_le
  obtain ⟨f, u, v, hfuv⟩ := h
  exact ⟨fun s => ![f s 0, f s 1], u, v, by
    intro a
    fin_cases a
    · simpa using hfuv 0
    · simpa using hfuv 1⟩

/-- A rank-0 family is zero; hence any witness for τ has r > 0. -/
lemma pos_of_isSlicesOfRank_tau {r : ℕ} (h : IsSlicesOfRank r tau) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    obtain ⟨f, u, v, hfuv⟩ := h
    have h0 : tau 0 = 0 := by rw [hfuv 0]; simp
    have h1 : (tau 0) 0 0 = 1 := by simp [tau]
    rw [h0] at h1
    simp at h1
  · exact hr

/-! ### The assembled theorem -/

/-- The lower bound for the three-slice quaternion tensor. -/
theorem tau_rank_ge_seven {r : ℕ} (h : IsSlicesOfRank r tau) : 7 ≤ r := by
  have hr : 0 < r := pos_of_isSlicesOfRank_tau h
  -- τ's identity slice is nonzero.
  have h0 : tau 0 ≠ 0 := by
    intro hz
    have h1 : (tau 0) 0 0 = 1 := by simp [tau]
    rw [hz] at h1
    simp at h1
  -- Peel the pivot slice.
  obtain ⟨l₁, l₂, hpeel⟩ := substitution_pivot0 tau h0 h hr
  -- Name the corrected pencil slices.
  set u : Fin 4 → ℝ := ![-l₁, 1, 0, 0] with hu_def
  set w : Fin 4 → ℝ := ![-l₂, 0, 1, 0] with hw_def
  have hA : tau 1 - l₁ • tau 0 = Lmat u := by
    show Lmat ![0,1,0,0] - l₁ • (1 : Matrix (Fin 4) (Fin 4) ℝ) = Lmat u
    rw [Lmat_sub_smul_one]
    congr 1
    ext i
    fin_cases i <;> simp [hu_def]
  have hB : tau 2 - l₂ • tau 0 = Lmat w := by
    show Lmat ![0,0,1,0] - l₂ • (1 : Matrix (Fin 4) (Fin 4) ℝ) = Lmat w
    rw [Lmat_sub_smul_one]
    congr 1
    ext i
    fin_cases i <;> simp [hw_def]
  rw [hA, hB] at hpeel
  -- The peeled family bounds the pencil rank.
  have hle : pencilRank (Lmat u) (Lmat w) ≤ r - 1 :=
    pencilRank_le_of_drop_zero _ _ hpeel
  -- Normalize by GL-invariance.
  have huN : qN u ≠ 0 := ne_of_gt (qN_pos_of_one l₁)
  have hunit : IsUnit (Lmat u) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_Lmat, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 huN
  have hGL : pencilRank (Lmat u) (Lmat w) = pencilRank 1 ((Lmat u)⁻¹ * Lmat w) :=
    pencilRank_unit_left _ _ hunit
  -- Identify C = N(u)⁻¹ • Lmat m, m = ū w.
  set m : Fin 4 → ℝ := qmul (qconj u) w with hm_def
  have hC : (Lmat u)⁻¹ * Lmat w = (qN u)⁻¹ • Lmat m := by
    rw [Lmat_inv_eq u huN, Matrix.smul_mul, Lmat_mul]
  -- The (a, b) package: hmin by the quaternion quadratic (scaled by c²),
  -- hdisc by pencil_imaginary.
  set c : ℝ := (qN u)⁻¹ with hc_def
  have hc_pos : 0 < c := by
    rw [hc_def]
    exact inv_pos.mpr (qN_pos_of_one l₁)
  have hmin : (c • Lmat m) * (c • Lmat m)
      - (2 * (c * m 0)) • (c • Lmat m)
      + (c^2 * qN m) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    have collect : (c • Lmat m) * (c • Lmat m)
        - (2 * (c * m 0)) • (c • Lmat m)
        + (c^2 * qN m) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
        = (c^2) • (Lmat m * Lmat m - (2 * m 0) • Lmat m
            + qN m • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
        smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring_nf
    rw [collect, Lmat_quad, smul_zero]
  have hIm : m 1^2 + m 2^2 + m 3^2 = l₁^2 + l₂^2 + 1 := by
    have him := pencil_imaginary l₁ l₂
    simpa [hm_def, hu_def, hw_def] using him
  have hdisc : (c * m 0)^2 < c^2 * qN m := by
    have hqNm : qN m = m 0^2 + (m 1^2 + m 2^2 + m 3^2) := by
      simp [qN]; ring
    rw [hqNm, hIm]
    nlinarith [sq_nonneg (c * m 0), sq_nonneg c, hc_pos,
      mul_pos (mul_pos hc_pos hc_pos)
        (by positivity : (0:ℝ) < l₁^2 + l₂^2 + 1)]
  -- The pencil bound.
  have hsix : 6 ≤ pencilRank 1 (c • Lmat m) := by
    have hmain := pencil_rank_ge (n := 4) (by decide) (c • Lmat m)
      (c * m 0) (c^2 * qN m) hdisc hmin
    omega
  -- Chain: 6 ≤ pencilRank 1 C = pencilRank (Lmat u) (Lmat w) ≤ r − 1.
  rw [hC] at hGL
  have hchain : 6 ≤ r - 1 := le_trans hsix (hGL ▸ hle)
  omega

/-- Headline form (ledger statement): the three-slice quaternion tensor `τ`
    has real slice rank at least `7`.  Companion to `eighteen_le_slicesRank_T_O`. -/
theorem seven_le_slicesRank_tau : 7 ≤ slicesRank tau := by
  have hne : {r | IsSlicesOfRank r tau}.Nonempty :=
    ⟨_, isSlicesOfRank_total tau⟩
  exact tau_rank_ge_seven (Nat.sInf_mem hne)

end OctoRank
