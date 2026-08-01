/- Krawczyk.lean — the existence principle behind the upper bound.

   The rank-25 CP residual g(A,B,C) := (∑ₛ Aₚₛ Bᵦₛ Cᵧₛ) − (T_O)ₚᵦᵧ is a
   polynomial map ℝ^600 → ℝ^512 whose zeros are exactly the 25-term
   decompositions of T_O.  `krawczyk_exists` proves the abstract existence
   theorem: if the Newton map x ↦ x − Y·g(x) is a contraction mapping a
   closed box into itself and Y·- is injective, then g has a zero in the
   box (Banach fixed point).  `krawczyk_exists_of_bounds` reduces those
   hypotheses to numeric bounds on the certificate data via the mean value
   inequality, and `slicesRank_le_of_residual_zero` converts a residual
   zero into a rank-25 slice decomposition of T_O. -/
import OctoRank.Oct18
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue

open Matrix

namespace OctoRank.Krawczyk

/-- The Krawczyk / interval-Newton existence principle.  A Krawczyk
    certificate proves the Newton map `T x := x − Y·g(x)` is a contraction
    on the box, so the fixed point comes from Banach
    (`ContractingWith.exists_fixedPoint'`).  Hypotheses: `hmapsTo` (T maps
    the closed box into itself), `hlip` (T is `K`-Lipschitz on the box),
    `hK : K < 1`, and `hYinj` (`Y·-` injective, without which `Y·g(p)=0`
    would not give `g(p)=0`).  Conclusion: `g` has a zero in the box. -/
theorem krawczyk_exists {N : ℕ} (g : (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) (Y : Matrix (Fin N) (Fin N) ℝ)
    (hYinj : Function.Injective Y.mulVec)
    (ρ : ℝ) (K : NNReal) (hK : K < 1)
    (hmapsTo : Set.MapsTo (fun x => x - Y.mulVec (g x))
      (Metric.closedBall x₀ ρ) (Metric.closedBall x₀ ρ))
    (hlip : LipschitzOnWith K (fun x => x - Y.mulVec (g x))
      (Metric.closedBall x₀ ρ))
    (hx₀ : x₀ ∈ Metric.closedBall x₀ ρ) :
    ∃ x ∈ Metric.closedBall x₀ ρ, g x = 0 := by
  set T : (Fin N → ℝ) → (Fin N → ℝ) := fun x => x - Y.mulVec (g x) with hT
  set s := Metric.closedBall x₀ ρ with hs
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hcontr : ContractingWith K (hmapsTo.restrict T s s) := by
    refine ⟨hK, fun a b => ?_⟩
    simp only [Subtype.edist_eq, Set.MapsTo.val_restrict_apply]
    exact hlip a.2 b.2
  obtain ⟨y, hys, hfy, _, _⟩ :=
    hcontr.exists_fixedPoint' hsc hmapsTo hx₀ (edist_ne_top _ _)
  refine ⟨y, hys, ?_⟩
  -- y is a fixed point of T:  y - Y·g(y) = y ⟹ Y·g(y) = 0 ⟹ g(y) = 0.
  have e : T y = y := hfy
  rw [hT] at e
  simp only at e
  have hYg : Y.mulVec (g y) = 0 := sub_eq_self.mp e
  have : Y.mulVec (g y) = Y.mulVec 0 := by rw [hYg, Matrix.mulVec_zero]
  exact hYinj this

/-- Reduction of the existence hypotheses to numeric facts about the
    certificate data.  If the Newton map `T x := x − Y·g(x)` has fderiv
    bounded by `K < 1` in operator norm over the closed box (the
    contraction, from the interval Jacobian enclosure), `Y·-` is injective,
    and the margin `dist(T x₀, x₀) ≤ (1−K)ρ` holds, then `g` has a zero in
    the box.  The contraction and margin are exactly the quantities the
    verification scripts evaluate. -/
theorem krawczyk_exists_of_bounds {N : ℕ} (g : (Fin N → ℝ) → (Fin N → ℝ))
    (x₀ : Fin N → ℝ) (Y : Matrix (Fin N) (Fin N) ℝ)
    (hYinj : Function.Injective Y.mulVec)
    (ρ : ℝ) (K : NNReal) (hK : K < 1)
    (hgdiff : Differentiable ℝ g)
    (hfd : ∀ x ∈ Metric.closedBall x₀ ρ,
      ‖fderiv ℝ (fun z => z - Y.mulVec (g z)) x‖₊ ≤ K)
    (hmargin : dist (x₀ - Y.mulVec (g x₀)) x₀ ≤ (1 - (K : ℝ)) * ρ) :
    ∃ x ∈ Metric.closedBall x₀ ρ, g x = 0 := by
  set T : (Fin N → ℝ) → (Fin N → ℝ) := fun z => z - Y.mulVec (g z) with hT
  -- The Newton map is differentiable (g is; `Y·-` is a continuous linear map).
  have hYlin : Differentiable ℝ (fun z : Fin N → ℝ => Y.mulVec z) := by
    have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Y)).differentiable
    simpa [LinearMap.coe_toContinuousLinearMap, Matrix.mulVecLin_apply] using h
  have hTdiff : Differentiable ℝ T :=
    differentiable_id.sub (hYlin.comp hgdiff)
  -- basic positivity facts
  have hKlt : (K : ℝ) < 1 := by exact_mod_cast hK
  have h1mK : 0 < 1 - (K : ℝ) := by linarith
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    rw [not_le] at h
    exact absurd (le_trans dist_nonneg hmargin)
      (not_le.mpr (mul_neg_of_pos_of_neg h1mK h))
  -- Contraction on the (convex) box via the mean value inequality.
  have hlip : LipschitzOnWith K T (Metric.closedBall x₀ ρ) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hTdiff x) hfd
      (convex_closedBall x₀ ρ)
  -- Self-map: dist(T x, x₀) ≤ K·dist(x,x₀) + (1−K)ρ ≤ Kρ + (1−K)ρ = ρ.
  have hmapsTo : Set.MapsTo T (Metric.closedBall x₀ ρ) (Metric.closedBall x₀ ρ) := by
    intro x hx
    have hxρ : dist x x₀ ≤ ρ := by rwa [Metric.mem_closedBall] at hx
    have h1 : dist (T x) (T x₀) ≤ (K : ℝ) * dist x x₀ :=
      hlip.dist_le_mul x hx x₀ (Metric.mem_closedBall_self hρ0)
    have h2 : dist (T x) x₀ ≤ dist (T x) (T x₀) + dist (T x₀) x₀ := dist_triangle _ _ _
    rw [Metric.mem_closedBall]
    have hstep : (K : ℝ) * dist x x₀ ≤ (K : ℝ) * ρ :=
      mul_le_mul_of_nonneg_left hxρ K.coe_nonneg
    calc dist (T x) x₀ ≤ (K : ℝ) * dist x x₀ + (1 - (K : ℝ)) * ρ :=
            le_trans h2 (add_le_add h1 hmargin)
      _ ≤ (K : ℝ) * ρ + (1 - (K : ℝ)) * ρ := by linarith
      _ = ρ := by ring
  have hx₀mem : x₀ ∈ Metric.closedBall x₀ ρ := by
    rw [Metric.mem_closedBall, dist_self]; exact hρ0
  exact krawczyk_exists g x₀ Y hYinj ρ K hK hmapsTo hlip hx₀mem

/-- Slice rank is invariant under transposing every slice: a witness
    `(f, u, v)` for `S` is a witness `(f, v, u)` for `Sᵀ`, because
    `(vecMulVec u v)ᵀ = vecMulVec v u`.  This makes the convention note on the
    bridge lemma below a theorem rather than a comment: the verification
    scripts' factor order maps to the bridge's by this transposition. -/
lemma isSlicesOfRank_transpose {k n r : ℕ}
    {S : Fin k → Matrix (Fin n) (Fin n) ℝ} :
    IsSlicesOfRank r S ↔ IsSlicesOfRank r (fun a => (S a)ᵀ) := by
  have key : ∀ T : Fin k → Matrix (Fin n) (Fin n) ℝ,
      IsSlicesOfRank r T → IsSlicesOfRank r (fun a => (T a)ᵀ) := by
    rintro T ⟨f, u, v, h⟩
    refine ⟨f, v, u, fun a => ?_⟩
    ext b c
    simp only [Matrix.transpose_apply, h a, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  refine ⟨key S, fun h => ?_⟩
  simpa only [Matrix.transpose_transpose] using key _ h

/-- Bridge: an exact zero of the octonion rank-25 residual gives a rank-25
    slice decomposition of `T_O`.  The `B`/`C` factor order here may differ
    from the verification scripts by a transposition of the last two tensor
    factors; by `isSlicesOfRank_transpose` either order yields the same bound. -/
theorem slicesRank_le_of_residual_zero
    (A B C : Fin 25 → Fin 8 → ℝ)
    (hzero : ∀ p b c : Fin 8,
      (∑ s, A s p * B s b * C s c) = Lmat8 (e8R p) b c) :
    IsSlicesOfRank 25 T_O := by
  refine ⟨fun s a => A s a, B, C, fun a => ?_⟩
  ext b c
  show Lmat8 (e8R a) b c = (∑ s, A s a • vecMulVec (B s) (C s)) b c
  rw [Matrix.sum_apply, ← hzero a b c]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]

/-- Bridge for the three-slice quaternion tensor `τ`: an exact zero of the
    rank-7 residual gives a rank-7 slice decomposition of `τ`.  Companion to
    `slicesRank_le_of_residual_zero`. -/
theorem slicesRank_le_of_residual_zero_tau
    (A : Fin 7 → Fin 3 → ℝ) (B C : Fin 7 → Fin 4 → ℝ)
    (hzero : ∀ p : Fin 3, ∀ b c : Fin 4,
      (∑ s, A s p * B s b * C s c) = tau p b c) :
    IsSlicesOfRank 7 tau := by
  refine ⟨A, B, C, fun a => ?_⟩
  ext b c
  show tau a b c = (∑ s, A s a • vecMulVec (B s) (C s)) b c
  rw [Matrix.sum_apply, ← hzero a b c]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]

/- The core results above are the Lean content of the upper-bound method:
   `krawczyk_exists` (existence from a contraction), `krawczyk_exists_of_bounds`
   (its reduction to numeric bounds via the mean value theorem), and
   `slicesRank_le_of_residual_zero` (a residual zero is a rank-25
   decomposition).  Applying them to the concrete rank-25 certificate reduces
   `slicesRank T_O ≤ 25` to the finite system of rational inequalities checked
   numerically in `verify/`; that numerical step is not carried out inside
   Lean here. -/

end OctoRank.Krawczyk
