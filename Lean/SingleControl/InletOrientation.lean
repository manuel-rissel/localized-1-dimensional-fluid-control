module
public import SingleControl.InletCoordinates
public import SingleControl.LastCutEffective
import Mathlib.Tactic.Linarith

/-! # Forward and reverse passages use the same harmonic normal lift -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough Planar.ArcControl
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {φ : ℝ → ℝ} {Y : H Ω}
local notation "μ" => volume.restrict Ω

theorem common_depth (dom : Domain Ω Γ) (v : Cut.OutwardLift p Y) :
    ∃ ρ : Plane → ℝ, Injection.Depth Ω ρ ∧
      ∀ y ∈ Ioo 0 c.L, speed ρ v.inward.Z (c.ξ y) = p.u y := by
  obtain ⟨ρ,hs,hk,hi,hw⟩ := dom.wall_function
  refine ⟨ρ,⟨hs,hk,fun x hx => (hi x).mp hx,fun x hx => (hw x hx).1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨g,hg,h₀,hn,he⟩ := dom.smooth x hx
    rw [(hw x hx).2,WallDepth.wallNormal_eq dom hx hg h₀ hn he,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  intro y hy
  have hc : y ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inl (Ioo_subset_Icc_self hy)
  have hx := c.frontier_mem dom hc
  obtain ⟨g,hg,h₀,hn,he,hg'⟩ := c.normal y hc
  rw [speed,← Planar.WallData.gradient_pair,(hw _ hx).2,
    WallDepth.wallNormal_eq dom hx hg h₀ hn he,← hg',v.inward_eq,Pi.neg_apply,
    show vector (-v.Z (c.ξ y)) = -vector (v.Z (c.ξ y)) from map_neg vectorEquiv _,
    inner_neg_left,neg_neg,v.normal _ hy]

variable (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
  (hd : c.Aligned d) {w : @HarmonicLifts (Wall.pair p hφ hne) _ _ d}
  (j : @TraceLifts (Wall.pair p hφ hne) _ _ d w)

include hd in
theorem common_lift (dom : Domain Ω Γ) (hy : ProfileLift p Y) (v : Cut.OutwardLift p Y) :
    @Realizes Ω (frontier Ω) (Wall.pair p hφ hne) d w
      v.stream j (2/3:ℝ) v.inward := by
  let pa : GatePair := Wall.pair p hφ hne
  have he : Y = oneLift j := hy.unique (profile_lift p hφ hne hd j) dom
  have hv := v.signed
  have h : ⇑(oneLift j) =ᵐ[μ] ⇑Y := by rw [he]
  filter_upwards [h,hv,Lp.coeFn_smul (2/3:ℝ) (j.velocity.second.val 0)] with x hx h₁ h₂
  rw [v.inward_eq,Pi.neg_apply,show vector (-v.Z x) = -vector (v.Z x)
    from map_neg vectorEquiv _,← h₁,← hx]
  exact h₂

end SingleControl.Reversal
