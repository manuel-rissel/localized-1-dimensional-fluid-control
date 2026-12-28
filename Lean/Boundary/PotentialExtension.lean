module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.KernelPair
public import Boundary.InwardSegment
public import Boundary.Segments

/-!
# Recovering a potential on the closed domain

Only the angular integral needs a local regularity theorem at the wall.
Its rotated gradient supplies the derivative of the logarithmic integral
in the fluid. A short translation into the fluid and the fundamental
theorem of calculus give a local extension of the latter. The derivative
on the wall is then fixed by continuity.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

omit spatialPair in
theorem Domain.extend_primitive (dom : Domain Ω Γ) {H : Plane → ℝ}
    (hi : ContDiffOn ℝ 1 H Ω) {D : Plane → Plane →L[ℝ] ℝ} (hc : ContDiff ℝ 1 D)
    (hd : ∀ x ∈ Ω, HasFDerivAt H (D x) x) :
    ∃ G : Plane → ℝ, ContDiff ℝ 1 G ∧ EqOn G H Ω ∧
      ∀ x ∈ closure Ω, HasFDerivAt G (D x) x := by
  have hw (x : Plane) (hx : x ∈ frontier Ω) : ∃ g : Plane → ℝ,
      ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω → g y = H y := by
    obtain ⟨v,hv⟩ := dom.inward_segment hx
    have hm := hv.self_of_nhds.1
    have h₁ := (hi.contDiffAt (dom.isOpen.mem_nhds hm)).comp x
      (show ContDiffAt ℝ 1 (fun y : Plane => y + v) x from contDiffAt_id.add contDiffAt_const)
    have h₂ := segment_integral (hc.clm_apply (contDiff_const (c := v))) v
    refine ⟨fun y => H (y + v) - ∫ t in (0:ℝ)..1, D (y + t • v) v,
      h₁.sub h₂.contDiffAt,?_⟩
    filter_upwards [hv] with y hy hΩ
    exact recover_primitive hd hc.continuous (hy.2 hΩ)
  obtain ⟨G,hG,he⟩ := global_of_local_finite (n := 1) dom.isOpen hi hw
  refine ⟨G,hG,he,fun x hx => ?_⟩
  have hh : Ω ⊆ {y | fderiv ℝ G y = D y} := by
    intro y hy
    have h : G =ᶠ[𝓝 y] H := (dom.isOpen.eventually_mem hy).mono fun _ hu => he hu
    exact h.fderiv_eq.trans (hd y hy).fderiv
  exact ((hG.differentiable (by simp) x).hasFDerivAt).congr_fderiv
    (closure_minimal hh (isClosed_eq (hG.continuous_fderiv (by simp)) hc.continuous) hx)

namespace WallExtension
variable {g : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension g c)

theorem potentials (dom : Domain Ω Γ) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (he : EqOn ψ a.stream Ω) :
    ∃ H : Plane → ℝ, ContDiff ℝ 1 H ∧
      (∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x) ∧
      a.Formula H := by
  have hd (x : Plane) (hx : x ∈ Ω) :
      HasFDerivAt a.head (Transit.dot (Extension.field ψ x)) x := by
    obtain ⟨hH,_,h₁,h₂⟩ := a.pair dom.isOpen hx
    have hh : ψ =ᶠ[𝓝 x] a.stream := (dom.isOpen.eventually_mem hx).mono fun _ hu => he hu
    apply hH.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates _ v,h₁,h₂]
    simp [Transit.dot,Extension.field,hh.fderiv_eq,mul_comm]
  have hf : ContDiff ℝ 1 (fun x => Transit.dot (Extension.field ψ x)) := by
    have hk : ContDiff ℝ 1 (Extension.field ψ) := (Extension.field_smooth hψ).of_le (by simp)
    exact (hk.fst.smul contDiff_const).add (hk.snd.smul contDiff_const)
  obtain ⟨H,hH,hc,hg⟩ := dom.extend_primitive (a.interior dom.isOpen).1 hf hd
  exact ⟨H,hH,hg,a.formula_of_eq hc⟩

end WallExtension
end LocalizedBoundary
