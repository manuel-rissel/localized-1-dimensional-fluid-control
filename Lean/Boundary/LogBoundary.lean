module
public import Boundary.HarmonicStream
public import Boundary.Parametrization
public import Boundary.SmoothCutoff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic wall data and limits on the unit circle

The pole lies strictly inside the fluid. A cutoff away from it gives smooth
ambient data agreeing with the logarithm of the distance on the wall. A
continuous function with constant boundary value has the same limit when
composed with the interior disc map, by compactness of its inverse images.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open HalfPlane Spatial Filter Metric Set
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

theorem Domain.logarithmic_data (h : Domain Ω Γ) (d : DiscMap Ω) (hr : SmoothDirichlet Ω) :
    ∃ u : Switched.Stream, u.Harmonic Ω ∧
      ∀ x ∈ frontier Ω, ‖plane.symm x - d.g 0‖ * Real.exp (-u.ψ x) = 1 := by
  let F := fun x => plane.symm x - d.g 0
  have hF : ContDiff ℝ ∞ F := plane.symm.contDiff.sub contDiff_const
  let U := {x | F x ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun hF.continuous continuous_const
  have hs : frontier Ω ⊆ U := by
    intro x hx he
    obtain ⟨y,hy,he'⟩ := d.bij.mapsTo (mem_ball_self zero_lt_one)
    have hxy := plane.symm.injective ((sub_eq_zero.mp he).trans he'.symm)
    exact (h.isOpen.frontier_eq ▸ hx : x ∈ closure Ω \ Ω).2 (hxy.symm ▸ hy)
  have hk : IsCompact (frontier Ω) :=
    h.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hl : ContDiffOn ℝ ∞ (fun x => Real.log ‖F x‖) U :=
    (hF.contDiffOn.norm ℝ (fun _ hx => hx)).log (fun _ hx => norm_ne_zero_iff.mpr hx)
  obtain ⟨p,hp,_,_,he,_⟩ := smooth_restriction hk ho hs hl
  obtain ⟨u,hu,hw⟩ := hr ⟨p,hp⟩
  refine ⟨u,hu,fun x hx => ?_⟩
  change ‖F x‖ * Real.exp (-u.ψ x) = 1
  have hu' : u.ψ x = Real.log ‖F x‖ := (hw hx).trans (he hx)
  rw [hu',Real.exp_neg,Real.exp_log (norm_pos_iff.mpr (hs hx)),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hs hx))]

theorem Domain.disc_boundary_limit (h : Domain Ω Γ) (d : DiscMap Ω) {v : ℂ → ℝ}
    (hv : Continuous v) (he : ∀ x ∈ frontier Ω, v (plane.symm x) = 1)
    (z : ℂ) (hz : ‖z‖ = 1) : Tendsto (v ∘ d.g) (𝓝[ball 0 1] z) (𝓝 1) := by
  let ψ := Function.invFunOn d.g (ball 0 1)
  have hi := d.bij.invOn_invFunOn
  have ho : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr h.isOpen
  have hc : ContinuousOn ψ (plane.symm '' Ω) :=
    (holomorphic_inverse isOpen_ball ho d.holo d.bij (d.bij.symm hi.symm) hi).continuousOn
  apply _root_.tendsto_nhds.mpr
  intro V hv₂ hv₁
  let K := closure Ω ∩ ((v ∘ plane.symm) ⁻¹' V)ᶜ
  have hk : IsCompact K := h.bounded.isCompact_closure.inter_right
    (hv₂.preimage (hv.comp plane.symm.continuous)).isClosed_compl
  have hs : K ⊆ Ω := by
    intro x hx
    by_contra hn
    have hw : x ∈ frontier Ω := ⟨hx.1,fun ht => hn (interior_subset ht)⟩
    exact hx.2 (show v (plane.symm x) ∈ V by rwa [he x hw])
  have him := image_mono (f := plane.symm) hs
  have hcompact := (hk.image plane.symm.continuous).image_of_continuousOn (hc.mono him)
  have hz' : z ∉ ψ '' (plane.symm '' K) := by
    rintro ⟨w,hw,rfl⟩
    exact (mem_ball_zero_iff.mp ((d.bij.symm hi.symm).mapsTo (him hw))).ne hz
  filter_upwards [self_mem_nhdsWithin, (hcompact.isClosed.isOpen_compl.eventually_mem hz').filter_mono
    nhdsWithin_le_nhds] with w hw hw'
  obtain ⟨x,hx,hex⟩ := d.bij.mapsTo hw
  change v (d.g w) ∈ V
  by_contra hn
  have hxK : x ∈ K := ⟨subset_closure hx,fun ht => hn (hex ▸ (show v (plane.symm x) ∈ V from ht))⟩
  exact hw' ⟨d.g w,⟨x,hxK,hex⟩,hi.1 hw⟩

end LocalizedBoundary
