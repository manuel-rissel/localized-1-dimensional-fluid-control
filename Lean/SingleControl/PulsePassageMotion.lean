module
public import SingleControl.PulsePassageOperator

/-! # The transported initial state, passive packet, and adjoint test shift -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian
open scoped Topology InnerProductSpace

namespace PartialMotion
variable {A : Set Plane} {B h ρ : ℝ} (m : PartialMotion A B h ρ)
local notation "μ" => volume.restrict (interior A)
local notation "X₀" => Scalar (interior A)

theorem adjoint {q : X₀} {ξ : Plane → ℝ} (hq : ⇑q =ᵐ[μ] ξ) :
    ⇑(m.operator.adjoint q) =ᵐ[μ] m.S.indicator (ξ ∘ m.F) := by
  have hm := (Lp.memLp q).ae_eq hq
  have hi := m.step.indicator_mem hm
  suffices he : m.operator.adjoint q = hi.toLp _ from he.symm ▸ hi.coeFn_toLp
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ ((m.step.adjoint (m.moves z) hm).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hq] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  · apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,mul_comm]

theorem adjoint_shift {q : X₀} {ξ : Plane → ℝ} (hq : ⇑q =ᵐ[μ] ξ) :
    ⇑(m.operator.adjoint q - q : X₀) =ᵐ[μ] Motion.testShift m.S m.F ξ := by
  filter_upwards [Lp.coeFn_sub (m.operator.adjoint q) q,m.adjoint hq,hq] with x he h₁ h₂
  rw [he,Pi.sub_apply,h₁,h₂,Motion.testShift,Pi.sub_apply]

/-- Both pieces of the pre-jump state use the same transport. -/
def passage (old : X₀) {Q : X₀} {u : Plane → ℝ} (hu : ⇑Q =ᵐ[μ] u) :
    Passage A B h ρ old (m.operator old) (m.operator Q) u where
  S := m.S
  D := m.D
  F := m.F
  inverse := m.inverse
  step := m.step
  thin := m.thin
  scale := m.scale
  left := m.left
  right := m.right
  targets := m.targets
  back := m.back
  old_move := m.moves old
  packet_move := m.operator_ae hu

theorem total (old Q : X₀) : m.operator (old+Q) = m.operator old + m.operator Q :=
  map_add _ _ _

theorem restart (w Q : X₀) : m.operator w = m.operator (w-Q) + m.operator Q := by
  rw [← m.total,sub_add_cancel]

/-- Ordinary pulses keep the whole fluid and may have arbitrarily small radii. -/
def stationary (A : Set Plane) {B h : ℝ} (ρ : ℝ) (hB : 0 ≤ B*h) : PartialMotion A B h ρ where
  S := interior A
  F := id
  step := by
    rw [image_id]
    exact ⟨Subset.rfl,Subset.rfl,isOpen_interior.measurableSet,MeasurePreserving.id _,
      fun x _ => by simpa using hB⟩
  injective := injOn_id _
  thin := fun _ hx => False.elim (hx.2 hx.1)
  scale := Or.inr fun _ _ => rfl

theorem stationary_operator (A : Set Plane) {B h : ℝ} (ρ : ℝ) (hB : 0 ≤ B*h)
    (z : Scalar (interior A)) :
    (stationary A ρ hB).operator z = z :=
  Lp.ext ((stationary A ρ hB).moves z).transported

end PartialMotion
end SingleControl.ImpulseGeneral
