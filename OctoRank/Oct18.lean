/- Oct18.lean — the lower bound R_ℝ(T_O) ≥ 18.
   Chain: T_O's slice family is (L_{e_p}) with the e_p independent; six
   peels reduce it to a pencil (L_u, L_v); M := L_ū L_v satisfies
   M² − 2⟨u,v⟩M + N(u)N(v) = 0 (composition identity + polarization), with
   discriminant < 0 by strict Cauchy--Schwarz; C := N(u)⁻¹ M and the
   pencil bound at n = 8 give 12.  Result: 6 + 12 = 18. -/
import OctoRank.Oct18Identities
import OctoRank.Oct18Peel
import OctoRank.Pencil
import OctoRank.Substitution

open Matrix

namespace OctoRank

/-- Step 3 (normalized): every independent octonion pencil has rank ≥ 12. -/
theorem octonion_pencil_ge (u v : Fin 8 → ℝ)
    (hind : LinearIndependent ℝ ![u, v]) {r : ℕ}
    (h : IsSlicesOfRank r (pencil (Lmat8 u) (Lmat8 v))) :
    12 ≤ r := by
  -- (1) u ≠ 0 and N8 u > 0
  have hu : u ≠ 0 := by simpa using hind.ne_zero 0
  have hNpos : 0 < N8 u := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have h1 : (0:ℝ) < u i ^ 2 := by
      have : u i ≠ 0 := by simpa using hi
      positivity
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
  have hN : N8 u ≠ 0 := hNpos.ne'
  -- (2) L_u is a unit; the witness bounds the pencil rank
  have hunit : IsUnit (Lmat8 u) := Lmat8_isUnit hu
  have hle : pencilRank (Lmat8 u) (Lmat8 v) ≤ r := Nat.sInf_le h
  -- (3) GL-invariance to the (1, C) normal form
  have hGL : pencilRank (Lmat8 u) (Lmat8 v)
      = pencilRank 1 ((Lmat8 u)⁻¹ * Lmat8 v) :=
    pencilRank_unit_left _ _ hunit
  -- (4) identify the inverse:  (L_u)⁻¹ = N(u)⁻¹ • L_ū
  have hInv : (Lmat8 u)⁻¹ = (N8 u)⁻¹ • Lmat8 (conj8 u) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Lmat8_conj_mul_self, smul_smul, inv_mul_cancel₀ hN,
      one_smul]
  -- (5) C = c • M with c = N(u)⁻¹, M = L_ū L_v
  set M : Matrix (Fin 8) (Fin 8) ℝ := Lmat8 (conj8 u) * Lmat8 v with hM_def
  set c : ℝ := (N8 u)⁻¹ with hc_def
  have hC : (Lmat8 u)⁻¹ * Lmat8 v = c • M := by
    rw [hInv, Matrix.smul_mul]
  -- (6) the unscaled quadratic:  M² − 2⟨u,v⟩M + N(u)N(v)·1 = 0
  have hvu : Lmat8 (conj8 v) * Lmat8 u
      = (2 * inn8 u v) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - M :=
    eq_sub_of_add_eq' (Lmat8_polar u v)
  have hMX : M * (Lmat8 (conj8 v) * Lmat8 u)
      = (N8 u * N8 v) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    calc M * (Lmat8 (conj8 v) * Lmat8 u)
        = Lmat8 (conj8 u) * (Lmat8 v * Lmat8 (conj8 v)) * Lmat8 u := by
          rw [hM_def]; simp only [Matrix.mul_assoc]
      _ = Lmat8 (conj8 u) * (N8 v • (1 : Matrix (Fin 8) (Fin 8) ℝ))
            * Lmat8 u := by rw [Lmat8_mul_conj_self]
      _ = N8 v • (Lmat8 (conj8 u) * Lmat8 u) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (N8 u * N8 v) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
          rw [Lmat8_conj_mul_self, smul_smul, mul_comm]
  have hMquad : M * M - (2 * inn8 u v) • M
      + (N8 u * N8 v) • (1 : Matrix (Fin 8) (Fin 8) ℝ) = 0 := by
    have h' : (2 * inn8 u v) • M - M * M
        = (N8 u * N8 v) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
      have := hMX
      rw [hvu, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at this
      exact this
    have hneg : M * M - (2 * inn8 u v) • M
        = -((2 * inn8 u v) • M - M * M) := (neg_sub _ _).symm
    rw [hneg, h', neg_add_cancel]
  -- (7) scale by c²  (mirror of Tau7's `collect`)
  have hmin : (c • M) * (c • M) - (2 * (c * inn8 u v)) • (c • M)
      + (c^2 * (N8 u * N8 v)) • (1 : Matrix (Fin 8) (Fin 8) ℝ) = 0 := by
    have collect : (c • M) * (c • M) - (2 * (c * inn8 u v)) • (c • M)
        + (c^2 * (N8 u * N8 v)) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
        = (c^2) • (M * M - (2 * inn8 u v) • M
            + (N8 u * N8 v) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
        smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> ring_nf
    rw [collect, hMquad, smul_zero]
  -- (8) the discriminant, from strict Cauchy–Schwarz
  have hlt : (inn8 u v)^2 < N8 u * N8 v := inn8_sq_lt_of_linearIndependent hind
  have hc2 : (0:ℝ) < c^2 := by
    have : c ≠ 0 := by rw [hc_def]; exact inv_ne_zero hN
    positivity
  have hdisc : (c * inn8 u v)^2 < c^2 * (N8 u * N8 v) := by
    calc (c * inn8 u v)^2 = c^2 * (inn8 u v)^2 := by ring
      _ < c^2 * (N8 u * N8 v) := mul_lt_mul_of_pos_left hlt hc2
  -- (9) the pencil floor at n = 8 and the chain
  have hmain : 8 + 8/2 ≤ pencilRank 1 (c • M) :=
    pencil_rank_ge (n := 8) (by decide) (c • M) (c * inn8 u v)
      (c^2 * (N8 u * N8 v)) hdisc hmin
  rw [hC] at hGL
  rw [hGL] at hle
  omega

/-- MAIN THEOREM: the octonion multiplication tensor has real (slice)
    rank at least 18. -/
theorem oct_rank_ge_eighteen {r : ℕ} (h : IsSlicesOfRank r T_O) : 18 ≤ r := by
  -- The slice family of T_O is (L_{e_p}); the e_p are the standard basis.
  have hLI : LinearIndependent ℝ e8R := by
    have he : e8R = ⇑(Pi.basisFun ℝ (Fin 8)) := by
      funext i j
      simp [e8R, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [he]
    exact (Pi.basisFun ℝ (Fin 8)).linearIndependent
  -- The pencil floor at n = 8 (Step 3): 8 + 8/2 = 12.
  have hpencil : ∀ u v : Fin 8 → ℝ, LinearIndependent ℝ ![u, v] →
      ∀ {r : ℕ}, IsSlicesOfRank r (pencil (Lmat8 u) (Lmat8 v)) →
        8 + 8 / 2 ≤ r := by
    intro u v hind r hr
    have := octonion_pencil_ge u v hind hr
    omega
  -- Six peels via the induction engine: 8 + 8/2 + 6 = 18.
  have key := slicesRank_L_family_ge (n := 8) Lmat8 Lmat8_add Lmat8_smul
    Lmat8_eq_zero_iff hpencil 6 e8R hLI (r := r) h
  omega

/-- The headline form (ledger statement): the octonion multiplication
    tensor has real slice rank at least 18. -/
theorem eighteen_le_slicesRank_T_O : 18 ≤ slicesRank T_O := by
  have hne : {r | IsSlicesOfRank r T_O}.Nonempty :=
    ⟨_, isSlicesOfRank_total T_O⟩
  exact oct_rank_ge_eighteen (Nat.sInf_mem hne)

end OctoRank
