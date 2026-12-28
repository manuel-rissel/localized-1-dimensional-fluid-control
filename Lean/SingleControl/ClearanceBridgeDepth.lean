module
public import SingleControl.ClearanceBridgeInvariant
public import SingleControl.FoldWallTrace

/-! # Boundary distance and the sign of the outward field off the inlet -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open Metric SingleControl.Separate SingleControl.Reflection SingleControl.Reversal
open Planar.InletProof (flux flux_out)

variable {ρ : Plane → ℝ} {x : Plane}

theorem unit_gradient (dom : Domain Ω Γ) (hx : x ∈ frontier Ω)
    (hn : gradient ρ x = WallDepth.wallNormal dom x) : ‖gradient ρ x‖ = 1 := by
  obtain ⟨g,hg,h₀,hn',hw⟩ := dom.smooth x hx
  rw [hn,WallDepth.wallNormal_eq dom hx hg h₀ hn' hw,
    norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn')]

/-- A lower depth bound follows from strict differentiability at the
contact point. No projection to a globally chosen collar is needed. -/
theorem depth (dom : Domain Ω Γ) (hx : x ∈ frontier Ω)
    (hρ : ContDiff ℝ ∞ ρ) (hi : ∀ z, z ∈ Ω ↔ ρ z < 0)
    (hw : ρ x = 0 ∧ gradient ρ x = WallDepth.wallNormal dom x) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω → wallDist Ω y ≤ C * (-ρ y) := by
  let v : Plane := (2:ℝ) • vectorEquiv.symm (gradient ρ x)
  have hv : fderiv ℝ ρ x v = 2 := by
    rw [← Planar.WallData.gradient_pair,← vectorEquiv_apply]
    simp only [v,map_smul,ContinuousLinearEquiv.apply_symm_apply,real_inner_smul_left,
      real_inner_self_eq_norm_sq,unit_gradient dom hx hw.2,one_pow,mul_one]
  have hne : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    norm_num at hv
  have hp := norm_pos_iff.mpr hne
  have hl := (hρ.hasStrictFDerivAt (x := x) (by simp)).isLittleO.def (inv_pos.mpr hp)
  let z := fun y => y + (-ρ y) • v
  have hz : Continuous z := continuous_id.add (hρ.continuous.neg.smul continuous_const)
  have ht : Tendsto (fun y => (z y,y)) (𝓝 x) (𝓝 (x,x)) := by
    simpa only [z,hw.1,neg_zero,zero_smul,add_zero,id_eq] using (hz.prodMk continuous_id).tendsto x
  refine ⟨_,hp,?_⟩
  filter_upwards [ht.eventually hl] with y hy
  intro hy'
  have hn := (hi y).mp hy'
  have he : z y - y = -ρ y • v := add_sub_cancel_left _ _
  change ‖ρ (z y) - ρ y - fderiv ℝ ρ x (z y - y)‖ ≤ ‖v‖⁻¹ * ‖z y - y‖ at hy
  rw [he,map_smul,hv,smul_eq_mul,norm_smul_of_nonneg (neg_nonneg.mpr hn.le),
    mul_comm (-ρ y) ‖v‖,inv_mul_cancel_left₀ hp.ne',Real.norm_eq_abs] at hy
  have h0 : 0 ≤ ρ (z y) := by linarith only [(abs_le.mp hy).1]
  by_contra! hb
  have hdist : dist (z y) y < wallDist Ω y := by
    rw [dist_eq_norm,he,norm_smul_of_nonneg (neg_nonneg.mpr hn.le),mul_comm]
    exact hb
  exact h0.not_gt ((hi _).mp (dom.wall_ball hy' hdist))

theorem off_inlet (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hw : ∀ z ∈ frontier Ω, ρ z = 0 ∧ gradient ρ z = WallDepth.wallNormal dom z)
    (hx : x ∈ frontier Ω) (ho : x ∉ inlet c) : fderiv ℝ ρ x (m.Z x) ≤ 0 := by
  rw [← Planar.WallData.gradient_pair,real_inner_comm,(hw x hx).2,
    Signed.cut_field dom hY m hx.1,← Jgrad_eq,Fold.wall_flux_eq dom p hx]
  apply neg_nonpos.mpr
  by_cases hi : x ∈ c.ξ '' Planar.ArcControl.region c
  · obtain ⟨s,hs,rfl⟩ := hi
    rw [onWall_value _ hs]
    rcases hs with hs | hs
    · exact False.elim (ho ⟨s,Ioo_subset_Icc_self hs,rfl⟩)
    rw [flux_out p hs]
    exact (p.out_pos s hs).le
  rw [onWall_off _ hi]

end SingleControl.ClearanceBridge
