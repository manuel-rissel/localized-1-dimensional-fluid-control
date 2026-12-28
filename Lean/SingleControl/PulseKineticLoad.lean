module

public import SingleControl.PulseJumpEnergy
public import SingleControl.PulseBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# The packet terms as a kinetic energy load

The extra square-integrability here is for one fixed mesh. The uniform
bound used later is the L¹ estimate for the full flux.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 650000

variable {A Γ Ω : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T C S B D : ℝ}

namespace Flux
variable {s : Slot} {dom : Domain (interior A) Γ} {P z : ℝ → Scalar (interior A)}
  {Y : ℝ → H (interior A)} {W : H (interior A)}
local notation "μ" => volume.restrict (times s.stop s.r)

theorem Bounds.total_square (h : Bounds dom P z Y s.r s.stop S D)
    (hC : 0 ≤ C) (hW : ∀ᵐ x ∂volume.restrict (interior A), ‖W x‖ ≤ C)
    (hZ : AEStronglyMeasurable z μ) (hz : ∀ᵐ t ∂μ, ‖z t‖ ≤ S)
    (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hp : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict (interior A), ‖recover dom (P t) x‖ ≤ B) :
    MemLp (total dom s P z Y W) 2 μ := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s.smooth.continuous.continuousOn (s := times s.stop s.r))
  let F := fun t => total dom s P z Y W t - extra dom (P t) (z t) (Y t)
  have hm : AEStronglyMeasurable F μ :=
    (h.total_bound hC hW hZ hz).1.aestronglyMeasurable.sub h.square.aestronglyMeasurable
  have he : ∀ᵐ t ∂μ, ‖F t‖ ≤ |K| *(C*S) + B*S := by
    filter_upwards [hp,hz,ae_restrict_mem measurableSet_Icc] with t ht h' hs
    unfold F total residual
    rw [← add_assoc,add_sub_cancel_right]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((bounded _ hB ht).2.trans
      (mul_le_mul_of_nonneg_left h' hB)))
    rw [norm_smul]
    exact mul_le_mul ((hK t hs).trans (le_abs_self _)) ((bounded _ hC hW).2.trans
      (mul_le_mul_of_nonneg_left h' hC)) (norm_nonneg _) (abs_nonneg _)
  have hf := (small_time s.pos (by positivity) hm he).1
  have hf' := hf.add h.square
  change MemLp ((total dom s P z Y W - _) + _) 2 μ at hf'
  rwa [sub_add_cancel] at hf'

end Flux

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : ι → ℝ → E} {t : ℝ}

def pulseField (p : ι → Slot) (F : ι → ℝ → E) (t : ℝ) :=
  ∑ i, (Flux.times (p i).stop (p i).r).indicator (F i) t

def SquareField (p : ι → Slot) (F : ι → ℝ → E) : Prop :=
  ∀ i, MemLp (F i) 2 (volume.restrict (Flux.times (p i).stop (p i).r))

omit [InnerProductSpace ℝ E] in
theorem SquareField.mem (hf : SquareField p F) (T : ℝ) :
    MemLp (pulseField p F) 2 (time T) := by
  refine (memLp_finsetSum Finset.univ (f := fun i =>
    (Flux.times (p i).stop (p i).r).indicator (F i)) ?_).mono_measure Measure.restrict_le_self
  exact fun i _ => (memLp_indicator_iff_restrict measurableSet_Icc).mpr (hf i)

theorem SquareField.integral (hf : SquareField p F) (G : E) (t : ℝ) :
    (∫ r in Ioc 0 t, ⟪pulseField p F r,G⟫_ℝ) =
    ∑ i, ∫ r in Ioc 0 t ∩ Flux.times (p i).stop (p i).r, ⟪F i r,G⟫_ℝ := by
  let A := fun i => (Flux.times (p i).stop (p i).r).indicator (F i)
  have h (i : ι) : IntegrableOn (A i) (Ioc 0 t) := by
    have : MemLp (A i) 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr (hf i)
    exact (this.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  simp only [pulseField,sum_inner]
  rw [integral_finsetSum _ (fun i _ => Integrable.inner_const (h i) G)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← setIntegral_indicator (t := Flux.times (p i).stop (p i).r) measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Flux.times (p i).stop (p i).r <;> simp [hr]

end

def dualFlux (Ω : Set Plane) : H Ω →L[ℝ] (X Ω →L[ℝ] ℝ) :=
  let G : X Ω →L[ℝ] H Ω := -((turnField Ω).comp (val Ω))
  let L : H Ω →L[ℝ] H Ω →L[ℝ] ℝ := innerSL ℝ
  let P : (H Ω →L[ℝ] ℝ) →L[ℝ] (X Ω →L[ℝ] ℝ) := G.precomp ℝ
  P.comp L

theorem dualFlux_apply (v : H Ω) (z : X Ω) : dualFlux Ω v z = ⟪v,testGradient z⟫_ℝ := rfl

theorem testGradient_norm (z : X Ω) : ‖testGradient z‖ = ‖val Ω z‖ := by
  rw [testGradient,norm_neg]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,turnField_inner,real_inner_self_eq_norm_sq]

end SingleControl.Pulse.Cartesian
