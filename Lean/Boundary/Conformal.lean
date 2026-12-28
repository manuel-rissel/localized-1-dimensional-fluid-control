module
public import Boundary.Reciprocal
public import Mathlib.Analysis.Complex.Basic

/-!
# From a holomorphic chart to the two real coordinate derivatives

The Cauchy–Riemann identity is needed only in the interior. An extension
off the upper half-plane can therefore be arbitrary there.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set Spatial Filter
open scoped Topology

abbrev plane := Complex.equivRealProdCLM

def realChart (g : ℂ → ℂ) (z : Plane) := plane (g (plane.symm z))

theorem realChart_bij {g : ℂ → ℂ} {Ω : Set Plane}
    (hg : BijOn g {z : ℂ | 0 < z.im} (plane.symm '' Ω)) :
    BijOn (realChart g) upper Ω := by
  have a : BijOn plane.symm upper {z : ℂ | 0 < z.im} := by
    refine ⟨fun x hx => ?_,plane.symm.injective.injOn,fun y hy => ⟨plane y,hy,?_⟩⟩
    · simpa [plane] using (show 0 < x.2 from hx)
    · exact plane.symm_apply_apply _
  have b : BijOn plane (plane.symm '' Ω) Ω := by
    refine ⟨?_,plane.injective.injOn,fun x hx => ⟨_,mem_image_of_mem plane.symm hx,?_⟩⟩
    · rintro x ⟨y,hy,rfl⟩
      rwa [plane.apply_symm_apply]
    · exact plane.apply_symm_apply _
  exact b.comp (hg.comp a)

theorem realChart_conformal {g : ℂ → ℂ} {F : Plane → Plane}
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (he : EqOn F (realChart g) upper)
    (z : Plane) (hz : z ∈ upper) :
    fderiv ℝ F z (0,1) = Transit.turn (fderiv ℝ F z (1,0)) := by
  have hu : IsOpen upper := isOpen_lt continuous_const continuous_snd
  have hmem : plane.symm z ∈ {z : ℂ | 0 < z.im} := by
    simpa [plane] using (show 0 < z.2 from hz)
  have hd : DifferentiableAt ℂ g (plane.symm z) :=
    (hg _ hmem).differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hmem)
  have hd' := plane.hasFDerivAt.comp z
    ((hd.hasFDerivAt.restrictScalars ℝ).comp z plane.symm.hasFDerivAt)
  have heq : F =ᶠ[𝓝 z] plane ∘ g ∘ plane.symm :=
    (hu.eventually_mem hz).mono fun x hx => he hx
  rw [heq.fderiv_eq, hd'.fderiv]
  let D := fderiv ℂ g (plane.symm z)
  change plane (D (plane.symm (0,1))) = Transit.turn (plane (D (plane.symm (1,0))))
  have h₁ : plane.symm (1,0) = 1 := by apply plane.injective; simp [plane]
  have h₂ : plane.symm (0,1) = Complex.I := by apply plane.injective; simp [plane]
  rw [h₁,h₂,show D Complex.I = Complex.I • D 1 by rw [← map_smul,smul_eq_mul,mul_one]]
  ext <;> simp [plane,Transit.turn]

end LocalizedBoundary.HalfPlane
