module
public import Boundary.WallJet
public import Boundary.PartialSmooth
public import Boundary.PoissonTransfer
public import Boundary.WallValue
public import Boundary.ClassicalPoisson
public import Boundary.HarmonicStream

/-!
# Smooth harmonic replacement from local extension

Solve Δu = Δs with zero trace. Sobolev estimates of every order and
the planar embedding provide a continuous family of all derivatives on
the closure and a smooth solution in the open domain. Local extensions
of this family suffice to recover an ambient smooth representative.
The zero trace is then pointwise and s − u has the prescribed wall values.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial MeasureTheory
open scoped ContDiff Topology

variable {Ω Γ : Set Plane}

/-- Interior smoothness and continuous representatives for all derivatives,
without assuming any extension theorem. -/
theorem Domain.poisson_family (h : Domain Ω Γ)
    {w ψ : Scalar Ω} {G : H Ω} (hw : WeakPoisson w ψ G)
    {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (he : ⇑w =ᵐ[volume.restrict Ω] f) :
    ∃ p : List (Fin 2) → Vec → ℝ, ClassicalFamily Ω p ∧
      ContDiffOn ℝ ∞ (p [] ∘ vectorEquiv) Ω ∧
      ⇑ψ =ᵐ[volume.restrict Ω] (p [] ∘ vectorEquiv) := by
  obtain ⟨v,hv,hve⟩ := h.poisson_all_orders hw hf he
  obtain ⟨p,hp,hc⟩ := h.classical_family hv
  have hi := partial_smooth (region_open h.isOpen) p hc.1 hc.2
  exact ⟨p,hc,hi.comp vectorEquiv.contDiff.contDiffOn (mapsTo_image _ _),
    hve.trans ((coord_volume h.isOpen).quasiMeasurePreserving.ae_eq_comp hp)⟩

theorem Domain.smooth_poisson (h : Domain Ω Γ) (hr : LocalSmoothExtension Ω)
    (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ u : Plane → ℝ, ContDiff ℝ ∞ u ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
      ∀ z ∈ Ω, fderiv ℝ (fderiv ℝ u) z (1,0) (1,0) +
        fderiv ℝ (fderiv ℝ u) z (0,1) (0,1) = f z := by
  have hk := h.bounded.isCompact_closure
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hm : MemLp f 2 (volume.restrict Ω) := by
    apply MemLp.of_bound hf.continuous.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem h.isOpen.measurableSet] with x hx using hM x (subset_closure hx)
  obtain ⟨B,_,hb⟩ := weak_poisson_compact h.isOpen h.bounded
  obtain ⟨ψ,hw⟩ := hb (hm.toLp f)
  obtain ⟨p,hc,hi,he⟩ := h.poisson_family hw hf hm.coeFn_toLp
  obtain ⟨u,hu,heq⟩ := global_of_local h.isOpen hi (hr p hc)
  have hv : ⇑ψ =ᵐ[volume.restrict Ω] u := he.trans ((ae_restrict_mem h.isOpen.measurableSet).mono fun _ hx => heq.symm hx)
  obtain ⟨hgrad,hΔ⟩ := hw.classical h.isOpen h.bounded hu hv hf.continuous hm.coeFn_toLp
  exact ⟨u,hu,h.wall_value hw.graph.zeroTrace hu hv hgrad,hΔ⟩

theorem Domain.smooth_dirichlet (h : Domain Ω Γ) (hr : LocalSmoothExtension Ω) :
    SmoothDirichlet Ω := by
  intro s
  let f := fun z => fderiv ℝ (fderiv ℝ s.ψ) z (1,0) (1,0) +
    fderiv ℝ (fderiv ℝ s.ψ) z (0,1) (0,1)
  have hs := s.smooth.fderiv_right (m := ∞) (by simp)
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have hf : ContDiff ℝ ∞ f := ((hd.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((hd.clm_apply contDiff_const).clm_apply contDiff_const)
  obtain ⟨u,hu,hw,hΔ⟩ := h.smooth_poisson hr f hf
  refine ⟨⟨s.ψ - u,s.smooth.sub hu⟩,?_,fun x hx => by simp [hw x hx]⟩
  intro z hz
  have he : fderiv ℝ (s.ψ - u) = fderiv ℝ s.ψ - fderiv ℝ u := by
    funext x
    exact ((s.smooth.differentiable (by simp) x).hasFDerivAt.sub
      (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  have hd' := ((hs.differentiable (by simp) z).hasFDerivAt.sub
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [he,hd',sub_apply]
  have h₀ := hΔ z hz
  unfold f at h₀
  linarith only [h₀]

end LocalizedBoundary
