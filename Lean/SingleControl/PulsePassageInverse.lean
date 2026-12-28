module
public import SingleControl.ImpulseGeneralRaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Partial area-preserving motions of the fluid -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian
open scoped Topology InnerProductSpace

/-- Geometry for a slot of radius ρ, before choosing any transported data.
Only the forward map acts on the surviving fluid. -/
structure PartialMotion (A : Set Plane) (B h ρ : ℝ) where
  S : Set Plane
  F : Plane → Plane
  step : Motion.Step (interior A) S (F '' S) F (B*h)
  injective : InjOn F S
  thin : Motion.Thin (interior A) S (B*h)
  scale : h ≤ B*ρ ∨ ∀ x ∈ S, F x = x

namespace PartialMotion
variable {A : Set Plane} {B h ρ : ℝ} (m : PartialMotion A B h ρ)

def D := m.F '' m.S

def inverse := Function.invFunOn m.F m.S

theorem measurable : MeasurableSet m.D :=
  m.step.measurable.image_of_measurable_injOn m.step.area.measurable m.injective

theorem left : LeftInvOn m.inverse m.F m.S := m.injective.leftInvOn_invFunOn

theorem right : RightInvOn m.inverse m.F m.D := fun _ hy => Function.invFunOn_eq hy

theorem back : MapsTo m.inverse m.D m.S := fun _ hy => Function.invFunOn_mem hy

theorem targets : MapsTo m.F m.S m.D := fun _ hx => mem_image_of_mem m.F hx

private theorem inverse_preimage (U : Set Plane) :
    m.inverse ⁻¹' U = m.F '' (m.S ∩ U) ∪
      (m.Dᶜ ∩ (fun _ : Plane => Classical.choice (inferInstance : Nonempty Plane)) ⁻¹' U) := by
  ext y
  by_cases hy : y ∈ m.D
  · rw [mem_preimage,mem_union,or_iff_left (fun h => h.1 hy)]
    constructor
    · exact fun h => ⟨m.inverse y,⟨m.back hy,h⟩,m.right hy⟩
    · rintro ⟨x,hx,rfl⟩
      rw [m.left hx.1]
      exact hx.2
  · have hn : y ∉ m.F '' (m.S ∩ U) := fun h => hy (image_mono inter_subset_left h)
    rw [mem_preimage,mem_union,or_iff_right hn,mem_inter_iff,mem_compl_iff,and_iff_right hy,
      mem_preimage,
      inverse,Function.invFunOn_neg hy]

theorem measurable_inverse : Measurable m.inverse := by
  intro U hU
  rw [m.inverse_preimage U]
  exact ((m.step.measurable.inter hU).image_of_measurable_injOn m.step.area.measurable
    (m.injective.mono inter_subset_left)).union (m.measurable.compl.inter (measurable_const hU))

theorem inverse_area :
    MeasurePreserving m.inverse (volume.restrict m.D) (volume.restrict m.S) := by
  refine ⟨m.measurable_inverse,?_⟩
  have he : m.inverse ∘ m.F =ᵐ[volume.restrict m.S] id :=
    (ae_restrict_mem m.step.measurable).mono (fun _ hx => m.left hx)
  rw [D,← m.step.area.map_eq,Measure.map_map m.measurable_inverse m.step.area.measurable,
    Measure.map_congr he,Measure.map_id]

theorem reverse : Motion.Step (interior A) m.D m.S m.inverse (B*h) := by
  refine ⟨m.step.target,m.step.survivors,m.measurable,m.inverse_area,?_⟩
  intro y hy
  have hd := m.step.small _ (m.back hy)
  rwa [m.right hy,dist_comm] at hd

end PartialMotion
end SingleControl.ImpulseGeneral
