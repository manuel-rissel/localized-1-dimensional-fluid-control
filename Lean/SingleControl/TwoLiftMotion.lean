module
public import SingleControl.TwoLiftFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong vorticity with a prescribed normal drift and two wall components -/
@[expose] public noncomputable section
namespace SingleControl.TwoLift
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {h : Domain Ω Γ}
  {T : ℝ} {Y : H Ω} {x : Scalar Ω} {F G P J D : ℝ → H Ω}
  {α a b : ℝ → ℝ} {W Z : ℝ → Scalar Ω} {z₀ z₁ : Scalar Ω} {D₀ D₁ : H Ω}
  {ζ₀ ζ₁ : Plane → ℝ} {g : Signals c T}
local notation "μ" => volume.restrict Ω


/-- Solve after subtracting a fixed lift and its time flux. The affine
correction cancels the mixed transport terms when both equations are added. -/
theorem lifted (h : Domain Ω Γ) (hT : 0 < T) (x : Scalar Ω)
    (hf : MemLp F 2 (time T)) (hz : Continuous Z) (hd : Continuous D) (hj : Continuous J)
    (hw : WeakFlux T Z J) {M N : ℝ → Operator Ω} (hm : Continuous M) (hn : Continuous N)
    (hr : ∀ t, Right (M t) (recover h (Z t) + α t • Y)) (hl : ∀ t, Left h (N t) (Z t)) :
    ∃ (W : ℝ → Scalar Ω) (G P : ℝ → H Ω), W 0 = x ∧ ContinuousOn W (Icc 0 T) ∧
      MemLp G 2 (time T) ∧ (∀ᵐ t ∂time T, DirichletGraph (W t - Z t) (G t - D t)) ∧
      (∀ᵐ t ∂time T, ∀ᵐ y ∂μ, P t y = W t y • (recover h (W t) y + (α t • Y : H Ω) y)) ∧
      MemLp (fun t => P t - G t + turnField Ω (F t)) 2 (time T) ∧
      WeakFlux T W (fun t => P t - G t + turnField Ω (F t)) := by
  obtain ⟨U,R,Q,hi,hc,hR,hg,hQ,hs,he⟩ := homogeneous h hT (x - Z 0) hf
    (((hm.clm_apply hz).sub hd).sub hj) (hm.add hn)
  let P (t : ℝ) := Q t + M t (Z t) + (M t + N t) (U t)
  have ha : ((fun t => Q t - R t + turnField Ω (F t) +
      (M t (Z t) - D t - J t + (M t + N t) (U t))) + J) =
      fun t => P t - (R + D) t + turnField Ω (F t) := by
    ext1 t
    simp only [Pi.add_apply,P]
    abel
  have hJ := Injection.compact_mem (S := T) hj.continuousOn
  refine ⟨U+Z,R+D,P,by rw [Pi.add_apply,hi,sub_add_cancel],hc.add hz.continuousOn,
    hR.add (Injection.compact_mem hd.continuousOn),?_,?_,?_,?_⟩
  · simpa only [Pi.add_apply,add_sub_cancel_right] using hg
  · filter_upwards [hQ] with t ht
    exact mixed_product (hr t) (hl t) ht
  · exact (hs.add hJ).ae_eq (EventuallyEq.of_eq ha)
  · exact (Injection.flux_add he hw hs hJ).congr_flux (EventuallyEq.of_eq ha)

/-- Both smooth lift amplitudes may be nonzero at either endpoint. Only
the homogeneous residual is assigned the shifted initial vorticity. -/
theorem motion (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hT : 0 < T) (x : Scalar Ω) (hf : MemLp F 2 (time T))
    (hα : Continuous α) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ContDiff ℝ ∞ ζ₀) (h₁ : ContDiff ℝ ∞ ζ₁) :
    ∃ W G P, Motion h Y T x F α a b (read h h₀.continuous) (read h h₁.continuous)
      (read h (smooth_gradient h₀).continuous) (read h (smooth_gradient h₁).continuous) W G P := by
  let D₀ := read h (smooth_gradient h₀).continuous
  let D₁ := read h (smooth_gradient h₁).continuous
  have hd := (ha.continuous.smul (continuous_const (y := D₀))).add
    (hb.continuous.smul (continuous_const (y := D₁)))
  have hz := (ha.continuous.smul (continuous_const (y := read h h₀.continuous))).add
    (hb.continuous.smul (continuous_const (y := read h h₁.continuous)))
  obtain ⟨J,hJ,hw⟩ := sum_flux h T ha hb (read h h₀.continuous) (read h h₁.continuous)
  obtain ⟨M,N,hm,hn,hr,hl⟩ := time_multipliers h hY hα ha.continuous hb.continuous h₀ h₁
  obtain ⟨W,G,P,hi,hc,hg,ht,hv,hs,he⟩ := lifted h hT x hf hz hd hJ hw hm hn hr hl
  refine ⟨W,G,P,hi,hc,hg,?_,hv,hs,he⟩
  filter_upwards [ht] with t hh
  rw [sub_sub,sub_sub]
  exact hh

end SingleControl.TwoLift
