module
public import Boundary.SmoothCutoff
public import SingleControl.ConeHeatProfile
public import SingleControl.CollarSupport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Harmonic lift and solvability for arbitrary periodic wall profiles -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Passive SingleControl.CollarWave
variable {Ω E Γ A : Set Plane} {L δ R : ℝ} {f : Frame L} {q : ℝ → ℝ}

theorem stream_div (dom : Domain Ω Γ) (s : Switched.Stream) {U : H Ω}
    (hu : ⇑U =ᵐ[volume.restrict Ω] fun x => vector (Extension.field s.ψ x))
    (v : Plane → ℝ) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    ⟪gradTest Ω v hv hk,U⟫_ℝ = 0 := by
  obtain ⟨p,hp,hc,_,he,_⟩ := smooth_restriction dom.bounded.isCompact_closure
    isOpen_univ (subset_univ _) s.smooth.contDiffOn
  have hm := hv.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) hk
  have ht := gradient_zeroTrace v hv hk hs _ hm.coeFn_toLp.symm
    (turn ∘ gradient p) (turn.contDiff.comp (smooth_gradient hp))
    ((compact_gradient hc).comp_left (map_zero turn))
  simp only [divergence_turn_gradient hp,mul_zero,integral_zero,neg_zero] at ht
  rw [real_inner_comm,L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) ht
  filter_upwards [hu,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
  have hf : p =ᶠ[𝓝 x] s.ψ :=
    (dom.isOpen.eventually_mem hi).mono fun _ ha => he (subset_closure ha)
  have hu' : U x = turn (gradient p x) := by
    rw [hx]
    ext i
    fin_cases i <;> simp [vector,Extension.field,Spatial.gradient,hf.fderiv_eq]
  rw [hu']
  rfl

theorem stream_multiplier (dom : Domain Ω Γ) (s : Switched.Stream) (hs : s.Harmonic Ω) :
    ∃ (u : H1 Ω) (M : Scalar Ω →L[ℝ] H Ω), curlJet Ω u.val = 0 ∧
      ⇑(u.val 0) =ᵐ[volume.restrict Ω] (fun x => vector (Extension.field s.ψ x)) ∧
      Field M (Extension.field s.ψ) := by
  obtain ⟨u,hz,he⟩ := s.jet dom hs
  have hy := Extension.field_smooth s.smooth
  have hb : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖u.val 0 x‖ ≤ C := by
    obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
      (vectorEquiv.continuous.comp hy.continuous).continuousOn
    refine ⟨C,?_⟩
    filter_upwards [he,ae_restrict_mem dom.isOpen.measurableSet] with x hx hm
    rw [hx]
    exact hC x (subset_closure hm)
  obtain ⟨M,ha⟩ := bounded_multiplier hb
  refine ⟨u,M,hz,he,hy,⟨u.val 0,ha,stream_div dom s he⟩,fun z => ?_⟩
  filter_upwards [ha z,he] with x hz hy
  rw [hz,hy]

theorem primitive_lift (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (hq : ContDiff ℝ ∞ q) (hp : Function.Periodic q L) (h₀ : (∫ x in (0:ℝ)..L, q x) = 0) :
    ∃ s : Switched.Stream, s.Harmonic Ω ∧ f.flux (Extension.field s.ψ) = q := by
  let P : ℝ → ℝ := fun t => -(∫ x in (0:ℝ)..t, q x)
  have hP (t : ℝ) : HasDerivAt P (-q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable 0 t)
      (hq.continuous.stronglyMeasurableAtFilter _ _) hq.continuous.continuousAt).neg
  have hs : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hP t).differentiableAt, by
      rw [show deriv P = -q from funext fun t => (hP t).deriv]
      exact hq.neg⟩
  have hp' : Function.Periodic P L := by
    intro t
    unfold P
    rw [hp.intervalIntegral_add_eq_add 0 t hq.continuous.intervalIntegrable,zero_add,h₀,add_zero]
  obtain ⟨s,ha,he⟩ := b.harmonic_lift dom hp' hs
  refine ⟨s,ha,funext fun t => ?_⟩
  have hd := (s.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (f.dpoint t)
  rw [show s.ψ ∘ f.point = P from funext he] at hd
  have hu := hd.unique (hP t)
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hu
  simp [Frame.flux,dot,Extension.field,rotate] at hu ⊢
  linarith

end SingleControl.AppendixWall
