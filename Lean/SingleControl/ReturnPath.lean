module
public import SingleControl.ForwardRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The return path uses the smooth clock of the final cut -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}


def negPath (σ : ℝ) (x : Plane) (t : ℝ) := Y.Φ (σ-Cut.clock σ t) x

theorem negPath_end (σ : ℝ) (x : Plane) : negPath Y σ x 1 = x := by
  simp [negPath,Cut.clock_one,Y.identity]

theorem negPath_source (σ : ℝ) (x : Plane) : negPath Y σ x 0 = Y.Φ σ x := by
  simp [negPath,Cut.clock_zero]

theorem negPath_curve (σ : ℝ) (x : Plane) : Curve (negPath Y σ x) (Cut.speed (-Y.Z) σ) := by
  have h : ContDiff ℝ ∞ (negPath Y σ x) :=
    Y.joint.comp ((contDiff_const.sub (Cut.clock_smooth σ)).prodMk contDiff_const)
  refine ⟨h.of_le (by simp),(Cut.speed_smooth Y.smooth.neg σ).continuous.comp
    (continuous_id.prodMk h.continuous),?_⟩
  intro t
  have hd := vectorEquiv.hasFDerivAt.comp_hasDerivAt t
    ((Y.curve x _).scomp t ((Cut.clock_deriv σ t).const_sub σ))
  rw [map_smul,neg_smul] at hd
  rw [Cut.speed,Pi.neg_apply,show vector (-Y.Z (negPath Y σ x t)) =
    -vector (Y.Z (negPath Y σ x t)) from map_neg vectorEquiv _,smul_neg]
  exact hd

theorem collapse (σ : ℝ) (x : Plane) :
    posPath Y Z σ (negPath Y σ x 0) 0 = Z.Φ (-(σ^3*gain)) x := by
  rw [posPath_source,negPath_source,← Y.group,neg_add_cancel,Y.identity]

theorem return_follows (dom : Domain Ω Γ) (σ : ℝ)
    (hR : Ω ⊆ closedBall (0:Plane) R) :
    ∃ L ≥ 0, ∀ q > 0, ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ D : Drift Ω, Cut.Tracks D (-Y.Z) σ δ C →
        ∀ x : Plane, (∀ t ∈ Icc (0:ℝ) 1, negPath Y σ x t ∈ closedBall (0:Plane) R) →
        follows D (Cut.speed (-Y.Z) σ) (negPath Y σ x) L q := by
  obtain ⟨L,hL⟩ := (Cut.speed_smooth Y.smooth.neg σ).contDiffOn.exists_lipschitzOnWith
    (by simp) ((convex_Icc (0:ℝ) 1).prod (convex_closedBall _ _))
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) R))
  refine ⟨L,L.coe_nonneg,?_⟩
  intro q hq C
  have h : Tendsto (fun δ : ℝ => Real.sqrt δ * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).mul_const C
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos (arcWeight_pos L) hq))] with δ hδ
  rintro D ⟨e,hd,he⟩ x hx
  refine ⟨e,⟨hd.1,?_⟩,he.trans hδ.le⟩
  filter_upwards [hd.2,ae_restrict_mem measurableSet_Icc] with t ht ht'
  obtain ⟨hp,U,hu,hv⟩ := ht
  refine ⟨hp,U,hu,?_⟩
  filter_upwards [hv,ae_restrict_mem dom.isOpen.measurableSet] with y hy hyΩ
  have h' := hL.dist_le_mul (t,y) ⟨ht',hR hyΩ⟩ (t,negPath Y σ x t) ⟨ht',hx t ht'⟩
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at h'
  rw [one_mul] at hy
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hy
    (h'.trans (mul_le_mul_of_nonneg_left (spatial_distance _ _) L.coe_nonneg))).trans_eq
    (add_comm _ _))

end SingleControl.Reversal
