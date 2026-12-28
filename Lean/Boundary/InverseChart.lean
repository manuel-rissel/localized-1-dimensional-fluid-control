module
public import Boundary.Parametrization

/-!
# The inverse chart in the fluid

The inverse is only used inside the domain. In particular no assertion
about differentiating an inverse on the boundary is needed.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.WallExtension
open Spatial HalfPlane Set Function
variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ} (a : WallExtension d c)

def inverse : Plane → Plane :=
  realChart (invFunOn (d.g ∘ cayley a.phase) {z : ℂ | 0 < z.im})

theorem bij : BijOn a.F upper Ω := (d.bijective a.unitPhase).congr a.extend.symm

theorem leftInverse {z : Plane} (hz : z ∈ upper) : a.inverse (a.F z) = z := by
  have hm : plane.symm z ∈ {w : ℂ | 0 < w.im} := by
    simpa [plane] using (show 0 < z.2 from hz)
  have he := (d.bij.comp (cayley_bij a.unitPhase)).invOn_invFunOn.1 hm
  rw [a.extend hz]
  unfold inverse DiscMap.chart realChart
  rw [plane.symm_apply_apply,he,plane.apply_symm_apply]

theorem inverse_mem {x : Plane} (hx : x ∈ Ω) : a.inverse x ∈ upper := by
  obtain ⟨z,hz,rfl⟩ := a.bij.surjOn hx
  rwa [a.leftInverse hz]

theorem inverse_conformal (ho : IsOpen Ω) {x : Plane} (hx : x ∈ Ω) :
    DifferentiableAt ℝ a.inverse x ∧
    fderiv ℝ a.inverse x (0,1) = Transit.turn (fderiv ℝ a.inverse x (1,0)) := by
  let j := invFunOn (d.g ∘ cayley a.phase) {z : ℂ | 0 < z.im}
  have hb := d.bij.comp (cayley_bij a.unitPhase)
  have hi := hb.invOn_invFunOn
  have hu : IsOpen (plane.symm '' Ω) := plane.symm.toHomeomorph.isOpen_image.mpr ho
  have hj : DifferentiableOn ℂ j (plane.symm '' Ω) :=
    holomorphic_inverse (isOpen_lt continuous_const Complex.continuous_im) hu
      (d.holo.comp (cayley_holo _) (cayley_bij a.unitPhase).mapsTo) hb (hb.symm hi.symm) hi
  have hm := mem_image_of_mem plane.symm hx
  have hd := (hj _ hm).differentiableAt (hu.mem_nhds hm)
  have hd' := plane.hasFDerivAt.comp x
    ((hd.hasFDerivAt.restrictScalars ℝ).comp x plane.symm.hasFDerivAt)
  refine ⟨hd'.differentiableAt,?_⟩
  change fderiv ℝ (plane ∘ j ∘ plane.symm) x (0,1) =
    Transit.turn (fderiv ℝ (plane ∘ j ∘ plane.symm) x (1,0))
  rw [hd'.fderiv]
  let D := fderiv ℂ j (plane.symm x)
  change plane (D (plane.symm (0,1))) = Transit.turn (plane (D (plane.symm (1,0))))
  have h₁ : plane.symm (1,0) = 1 := by apply plane.injective; simp [plane]
  have h₂ : plane.symm (0,1) = Complex.I := by apply plane.injective; simp [plane]
  rw [h₁,h₂,show D Complex.I = Complex.I • D 1 by rw [← map_smul,smul_eq_mul,mul_one]]
  ext <;> simp [plane,Transit.turn]

end LocalizedBoundary.WallExtension
