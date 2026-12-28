module
public import SingleControl.FoldTest
public import Boundary.HarmonicHopf
import Mathlib.Tactic.Linarith

/-! # Strict maximum principle on arbitrary open subdomains

The harmonic phase exists on the original simply connected domain.
An interior maximum on a possibly disconnected subdomain gives a
locally constant exponential, hence a constant on the original domain.
No regularity of the subdomain's boundary is required.
-/

@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

open HalfPlane Metric

theorem phase_const {U D : Set ℂ} {H : ℂ → ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) (hh : DifferentiableOn ℂ H U) (hH : Continuous H)
    (hd : IsOpen D) (hi : D ⊆ U) (hb : Bornology.IsBounded D) {M : ℝ}
    (hm : ∀ z ∈ frontier D, ‖H z‖ ≤ M) {z : ℂ} (hz : z ∈ D) (hmax : M ≤ ‖H z‖) :
    EqOn H (fun _ => H z) (closure U) := by
  have hl : IsMaxOn (norm ∘ H) D z := fun _ hy =>
    (Complex.norm_le_of_forall_mem_frontier_norm_le hb
      ⟨hh.mono hi,hH.continuousOn⟩ hm (subset_closure hy)).trans hmax
  have ht : H =ᶠ[𝓝 z] fun _ => H z := by
    refine Complex.eventually_eq_of_isLocalMax_norm ?_ (hl.isLocalMax (hd.mem_nhds hz))
    filter_upwards [ho.mem_nhds (hi hz)] with y hy
    exact hh.differentiableAt (ho.mem_nhds hy)
  exact ((hh.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (hi hz) ht).closure hH continuous_const

theorem phase (dom : Domain Ω Γ) {u : Switched.Stream} (hu : u.Harmonic Ω) (w : ℝ) :
    IsPreconnected (plane.symm '' Ω) ∧
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (plane.symm '' Ω) ∧ Continuous H ∧
      ∀ y ∈ closure Ω, ‖H (plane.symm y)‖ = Real.exp (w * u.ψ y) := by
  let U := plane.symm '' Ω
  have ho : IsOpen U := plane.symm.toHomeomorph.isOpen_image.mpr dom.isOpen
  obtain ⟨d⟩ := dom.discMap
  constructor
  · rw [← d.bij.image_eq]
    exact (convex_ball (0:ℂ) 1).isPreconnected.image _ d.holo.continuousOn
  have hi := d.bij.invOn_invFunOn
  have hbij := d.bij.symm hi.symm
  have hf := holomorphic_inverse isOpen_ball ho d.holo d.bij hbij hi
  obtain ⟨A,hA,hhol,he⟩ := dom.harmonic_phase d hf hi.symm hbij hu
  refine ⟨fun z => Complex.exp (w * A z), (hhol.const_mul _).cexp,
    (hA.continuous.const_mul _).cexp,fun y hy => ?_⟩
  simp [Complex.norm_exp,Complex.mul_re,he y hy]

theorem strict_bound (dom : Domain Ω Γ) {u : Switched.Stream} (hu : u.Harmonic Ω)
    {a b : Plane} (ha : a ∈ frontier Ω) (hb : b ∈ frontier Ω)
    (hne : u.ψ a ≠ u.ψ b) {D : Set Plane} (hd : IsOpen D) (hi : D ⊆ Ω)
    {M : ℝ} (hm : ∀ y ∈ frontier D, |u.ψ y| ≤ M) {z : Plane} (hz : z ∈ D) :
    |u.ψ z| < M := by
  by_contra! hmax
  obtain ⟨w,hw,he⟩ : ∃ w : ℝ, |w| = 1 ∧ w * u.ψ z = |u.ψ z| := by
    rcases le_total 0 (u.ψ z) with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩
  obtain ⟨hc,H,hh,hH,hg⟩ := phase dom hu w
  have hwall : ∀ y ∈ frontier (plane.symm '' D), ‖H y‖ ≤ Real.exp M := by
    rw [show frontier (plane.symm '' D) = plane.symm '' frontier D from
      (plane.symm.toHomeomorph.image_frontier D).symm]
    rintro _ ⟨y,hy,rfl⟩
    rw [hg y (closure_mono hi hy.1),Real.exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul,hw,one_mul]; exact hm y hy)
  have hmz : Real.exp M ≤ ‖H (plane.symm z)‖ := by
    rw [hg _ (subset_closure (hi hz)),he,Real.exp_le_exp]
    exact hmax
  have heq := phase_const (plane.symm.toHomeomorph.isOpen_image.mpr dom.isOpen) hc hh hH
    (plane.symm.toHomeomorph.isOpen_image.mpr hd) (image_mono hi)
    (plane.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (dom.bounded.subset hi))
    hwall (mem_image_of_mem _ hz) hmz
  have ht (x : Plane) (hx : x ∈ frontier Ω) : Real.exp (w * u.ψ x) = ‖H (plane.symm z)‖ := by
    rw [← hg x hx.1]
    exact congrArg norm (heq (by
      rw [← plane.symm.toHomeomorph.image_closure]
      exact mem_image_of_mem plane.symm.toHomeomorph hx.1))
  exact hne (mul_left_cancel₀ (show w ≠ 0 from fun h => by simp [h] at hw)
    (Real.exp_injective ((ht _ ha).trans (ht _ hb).symm)))

end SingleControl.Fold
