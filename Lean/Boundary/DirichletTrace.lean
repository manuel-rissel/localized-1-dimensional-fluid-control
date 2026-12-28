module
public import Boundary.HarmonicStream
public import Boundary.Conformal
public import Boundary.NeumannCover
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# The Dirichlet solution for the mean stream

Use the negative primitive of the averaged density as boundary data.
The Cartesian Laplace equation for this solution agrees with the
complex-plane Laplace equation used in harmonic uniqueness.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Filter Spatial HalfPlane InnerProductSpace Laplacian
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}

namespace Switched.Stream

omit spatialPair in
/-- The axes of the physical plane are the images of 1 and i. -/
theorem laplacian_plane (u : Switched.Stream) (z : ℂ) :
    Δ (u.ψ ∘ plane) z = fderiv ℝ (fderiv ℝ u.ψ) (plane z) (1,0) (1,0) +
      fderiv ℝ (fderiv ℝ u.ψ) (plane z) (0,1) (0,1) := by
  have he := (plane : ℂ →L[ℝ] Plane).iteratedFDeriv_comp_right u.smooth z
    (i := 2) (by simp)
  change iteratedFDeriv ℝ 2 (u.ψ ∘ plane) z = _ at he
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [he,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply]
  simp [plane]

omit spatialPair in
theorem Harmonic.on_plane {u : Switched.Stream} (hu : u.Harmonic Ω) (ho : IsOpen Ω) :
    HarmonicOnNhd (u.ψ ∘ plane) (plane ⁻¹' Ω) := by
  intro z hz
  refine ⟨((u.smooth.comp plane.contDiff).of_le (by simp)).contDiffAt, ?_⟩
  filter_upwards [(ho.preimage plane.continuous).eventually_mem hz] with w hw
  exact (u.laplacian_plane w).trans (hu _ hw)

omit spatialPair in
theorem harmonic_of_plane {u : Switched.Stream}
    (hu : HarmonicOnNhd (u.ψ ∘ plane) (plane ⁻¹' Ω)) : u.Harmonic Ω := by
  intro x hx
  have h := (hu (plane.symm x) (by simpa only [mem_preimage,plane.apply_symm_apply])).2.self_of_nhds
  rw [u.laplacian_plane,plane.apply_symm_apply] at h
  exact h

omit spatialPair in
theorem harmonic_iff_on_plane {u : Switched.Stream} (ho : IsOpen Ω) :
    u.Harmonic Ω ↔ HarmonicOnNhd (u.ψ ∘ plane) (plane ⁻¹' Ω) :=
  ⟨fun hu => hu.on_plane ho,harmonic_of_plane⟩

end Switched.Stream

namespace Spatial.Chart
variable (c : Chart Ω Γ)

omit spatialPair in
/-- Harmonic extension of the primitive of any admissible density. -/
theorem dirichlet_primitive (hD : SmoothDirichlet Ω) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (hl : Function.support q ⊆ Icc (1:ℝ) 4) (hm : (∫ y, q y) = 0) :
    ∃ u : Switched.Stream, u.Harmonic Ω ∧
      (∀ t ∈ Ioo (0:ℝ) 5, u.ψ (c.ξ t) = -(∫ y in (0:ℝ)..t, q y)) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 → u.ψ x = 0 := by
  obtain ⟨hp,hs,_⟩ := smooth_primitive hq
    (fun _ hy => Function.notMem_support.mp (fun h => hy (hl h))) hm
  obtain ⟨ψ,hψ,he,hz⟩ := c.extend_trace hp hs
  obtain ⟨u,hu,h⟩ := hD ⟨ψ,hψ⟩
  exact ⟨u,hu,fun t ht => (h (c.wall (c.image ht))).trans (he t ht),
    fun x hx ho => (h hx).trans (hz x hx ho).self_of_nhds⟩

/-- Mean stream with the normalization fixed on the exterior arc. -/
theorem dirichlet_trace (hD : SmoothDirichlet Ω) :
    ∃ u : Switched.Stream, u.Harmonic Ω ∧
      (∀ t ∈ Ioo (0:ℝ) 5, u.ψ (c.ξ t) = -(∫ y in (0:ℝ)..t, flux y)) ∧
      ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo (0:ℝ) 5 → u.ψ x = 0 := by
  have hf : ContDiff ℝ ∞ flux :=
    GatePair.P₁_smooth.fst.sub (GatePair.P₂_smooth.fst.div_const _)
  exact c.dirichlet_primitive hD hf
    (fun y hy => band (by_contra fun h => hy (off_gates h))) zero_mass

end Spatial.Chart
end LocalizedBoundary
