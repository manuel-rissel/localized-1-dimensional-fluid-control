module
public import SingleControl.MotionUniqueProduct
public import SingleControl.EndpointRankHeat
public import Boundary.WallMaximum
public import Planar.WallData.Stability

/-! # The two physical drift classes and the action on Dirichlet gradients -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "μ" => volume.restrict Ω

open Wall.Kinetic

/-- Only compactly supported tests enter the divergence condition. -/
def Sol (u : H Ω) : Prop :=
  ∀ q : Plane → ℝ, ∀ h : ContDiff ℝ ∞ q, ∀ k : HasCompactSupport q, tsupport q ⊆ Ω →
    ⟪gradTest Ω q h k,u⟫_ℝ = 0

/-- Both classes refer to the actual vector field. -/
def Regular (T : ℝ) (D : ℝ → H Ω) : Prop :=
  (∃ U : ℝ → H1 Ω, MemLp U ⊤ (volume.restrict (Icc (0:ℝ) T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), (U t).val 0 = D t) ∨
  (∃ U : ℝ → Lp Vec ⊤ μ, MemLp U 2 (volume.restrict (Icc (0:ℝ) T)) ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ⇑(U t) =ᵐ[μ] ⇑(D t))

structure Admissible (T : ℝ) (D : ℝ → H Ω) : Prop where
  regular : Regular T D
  sol : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), Sol (D t)

/-- A spatial operator representing the drift product with a Dirichlet
scalar, read from the gradient of that scalar. -/
def Represents (K : H Ω →L[ℝ] H Ω) (u : H Ω) : Prop :=
  ∀ {v : Scalar Ω} {P : H Ω}, DirichletGraph v P → Product v u (K P)

private theorem test_cancel {u : H Ω} (hu : Sol u) (q : TestSpace Ω) {B : H Ω}
    (hb : Product q.val u B) : ⟪testGrad Ω q,B⟫_ℝ = 0 := by
  let f := representative Ω q
  have hr : LocalizedBoundary.Represents q.val f := representative_represents q
  obtain ⟨h,k,hs,he⟩ := hr
  have hk : HasCompactSupport (f*f) := k.mul_right
  have hd := hu (f*f) (h.mul h) hk (tsupport_mul_subset_left.trans hs)
  have hi : ⟪gradTest Ω (f*f) (h.mul h) hk,u⟫_ℝ = 2 * ⟪gradTest Ω f h k,B⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [gradTest_ae Ω (f*f) (h.mul h) hk,gradTest_ae Ω f h k,hb,he]
      with x hx hy hf hz
    rw [hx,hy,hf,← hz]
    have hf' := h.differentiable (by simp) x
    have hg : gradient (f*f) x = f x • gradient f x + f x • gradient f x := by
      change gradMap (fderiv ℝ (f*f) x) = f x • gradMap (fderiv ℝ f x) +
        f x • gradMap (fderiv ℝ f x)
      rw [fderiv_mul hf' hf',map_add,map_smul]
    rw [hg,inner_add_left,real_inner_smul_left,real_inner_smul_right,two_mul]
  change ⟪gradTest Ω f h k,B⟫_ℝ = 0
  linarith

theorem Represents.cancel {K : H Ω →L[ℝ] H Ω} {u : H Ω} (r : Represents K u)
    (hu : Sol u) (hg : DirichletGraph z G) : ⟪G,K G⟫_ℝ = 0 := by
  obtain ⟨q,_,hq⟩ := hg
  have hd := K.continuous.continuousAt.tendsto.comp hq
  refine tendsto_nhds_unique (hq.inner (𝕜 := ℝ) hd)
    (tendsto_const_nhds.congr fun n => (test_cancel hu (q n) ?_).symm)
  exact r (show DirichletGraph (q n).val (testGrad Ω (q n)) from
    ⟨fun _ => q n,tendsto_const_nhds,tendsto_const_nhds⟩)

end SingleControl.DriftCompare
