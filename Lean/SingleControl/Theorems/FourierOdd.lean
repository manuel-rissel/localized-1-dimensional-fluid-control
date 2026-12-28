module
public import SingleControl.Theorems.FourierMotion
public import SingleControl.Theorems.FourierCriterion

/-! # Exclusion of even targets for odd forcing

Starting from rest with zero background force, the smooth solution
represents every weak solution on the full physical time interval.
Its pairing with a cosine centred at the symmetry centre is always zero.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar Planar.Fourier Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open Planar.FourierInteraction
open ControlFoundations.Registry (period period_pos)
open FourierLeray (Frequency Coefficient)
open TorusFourier (fourier TorusL2)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (representativeField)
open scoped Topology ContDiff ComplexConjugate
attribute [local irreducible] TorusSobolev.HasOrder

namespace HalfTurn
open PhysicalTranslation (translate)
open ControlFoundations.Registry (L2 Solution pairing)
open Planar.FiniteControls (Signals total)
open PhysicalObservations (physical_add physical_sub)
open PhysicalForcedReference (field)
local notation "phys" => ControlFoundations.PhysicalObservations.physical
local notation "P" => ℝ × ℝ

theorem norm_turn (p : P) (u : SmoothField) : ‖phys (turn p u)‖ = ‖phys u‖ := by
  have h (v : SmoothField) : ‖phys v‖ = period * ‖realize 0 v‖ := by
    have he := EnergyApproximation.norm_physical v 0
    rw [zero_physical,sub_zero,map_zero] at he
    change ‖phys v‖ = period * ‖(realize 0 v).val - 0‖ at he
    rw [sub_zero,← SobolevScale.norm_eq_underlying_of_order_zero
      (by norm_num : ((0:ℕ):ℝ) = 0)] at he
    exact he
  rw [h,h]
  change period * ‖realize 0 (translate (p+p) (-pull u))‖ = _
  rw [PhysicalTranslation.norm_realize_translate,map_neg,norm_neg,
    ← reflect_realize,LinearIsometry.norm_map]

/-- Orthogonality is for the real pairing on the physical L² classes. -/
theorem orthogonal {p : P} {u v : SmoothField} (hu : turn p u = u) (hv : turn p v = -v) :
    pairing (phys u) (phys v) = 0 := by
  have he := norm_turn p (u + v)
  rw [map_add,hu,hv,← sub_eq_add_neg,physical_sub,physical_add] at he
  have sq := congrArg (fun t : ℝ => t^2) he
  simp only [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)] at sq
  change RCLike.re (inner ℂ (phys u) (phys v)) = 0
  linarith

/-- A translated cosine is even in space, so its velocity pushforward
under the half-turn is its negative. -/
theorem cosine_turn (k : Freq) (p : P) :
    turn p (translate p (phases.cosine k)) = -translate p (phases.cosine k) := by
  apply Subtype.ext
  funext x
  rw [turn_apply,PhysicalTranslation.translate_apply]
  change -(cosine k (tangent k)).val (p+p-x-p) =
    -(cosine k (tangent k)).val (x-p)
  rw [show p+p-x-p = -(x-p) by abel,cosine_apply,cosine_apply,map_neg,Real.cos_neg]

variable {ν T : ℝ} {ι : Type} [Fintype ι] {g : ι → SmoothField} {c : ι → ℝ → ℝ}
  {u : ℝ → L2} {p : P}

/-- Smooth representative on the entire prescribed interval, for any
positive viscosity and duration. -/
theorem smooth_from_rest (g : ι → SmoothField) (hν : 0 < ν) (hT : 0 < T)
    (hc : Signals T c) (hu : Solution ν T 0 (total 0 (fun i => representativeField (g i)) c) u) :
    ∃ w : ℝ → SmoothField, w 0 = 0 ∧ Motion (ν/period^2) T w (drive g c) ∧
      ∀ t ∈ Icc 0 T, u t = phys (w t) := by
  let D := ConstructedSmoothEvolution.smoothForce (ν/period^2)
    (div_pos hν (sq_pos_of_pos period_pos))
  let v := D.reference 0 solenoidalFields.zero_mem (family g hc) T
  have hi : v.state 0 = 0 := D.reference_initial _ _ _ _
  have he : field v.force = drive g c := rfl
  refine ⟨v.state,hi,⟨v.divergence,?_⟩,?_⟩
  · intro m t ht
    rw [← he]
    exact v.hasDerivAt m t ht
  have hv := SmoothReference.solution hν hT v
  rw [hi,zero_physical,he,show (fun t => phys (drive g c t)) =
    total 0 (fun i => representativeField (g i)) c from funext (drive_physical _ _)] at hv
  obtain ⟨hf,hr⟩ := Planar.FiniteControls.energy_total (rest_data T)
    (Eventually.of_forall (fun _ => rest_velocity.1)) (fun i => representativeField (g i)) hc
  exact fun _ ht => Planar.Periodic.order_one_unique hν hT hf hr hu hv ht

theorem drive_fixed (hg : ∀ i, turn p (g i) = g i) (c : ι → ℝ → ℝ) (t : ℝ) :
    turn p (drive g c t) = drive g c t := by
  simp only [drive,map_sum,map_smul,hg]

/-- Every physical solution is odd about p and misses the even target
at all times. No smoothness of the solution is assumed. -/
theorem solution_odd (hg : ∀ i, turn p (g i) = g i) (hν : 0 < ν) (hT : 0 < T)
    (hc : Signals T c) (hu : Solution ν T 0 (total 0 (fun i => representativeField (g i)) c) u) :
    ∃ w : ℝ → SmoothField, ∀ t ∈ Icc 0 T, u t = phys (w t) ∧
      (∀ x : P, (w t).val (p+p-x) = -(w t).val x) ∧
      ∀ k : Freq, pairing (u t) (phys (translate p (phases.cosine k))) = 0 := by
  obtain ⟨w,h₀,hw,he⟩ := smooth_from_rest g hν hT hc hu
  refine ⟨w,fun t ht => ?_⟩
  have ho := odd_motion hw (div_nonneg hν.le (sq_nonneg _)) p h₀ (drive_fixed hg c) t ht
  refine ⟨he t ht,fun x => ?_,fun k => ?_⟩
  · have h := congrArg (fun z : SmoothField => z.val x) ho
    rw [turn_apply] at h
    rw [← h,neg_neg]
  · rw [he t ht]
    exact orthogonal ho (cosine_turn k p)

/-- Even one nonzero cosine provides an admissible observation witnessing
failure of control by any family odd about a common point. -/
theorem no_control (hg : ∀ i, turn p (g i) = g i) {k : Freq} (hk : k ≠ 0) :
    ¬ FamilyControls (fun i => representativeField (g i)) := by
  intro h
  let v := translate p (phases.cosine k)
  have hv : v ∈ solenoidalFields :=
    ForcedGeometry.translated_solenoidal _ (cosine_divergence k)
  have hz : physicalMean v = 0 :=
    (PhysicalTranslation.translate_mean p _).trans (zero_mean k).1
  have hn : v ≠ 0 := by
    intro he
    have h' := congrArg (translate (-p)) he
    rw [show v = _ from rfl,PhysicalTranslation.translate_neg,map_zero] at h'
    exact cosine_ne hk h'
  obtain ⟨c,_,w,h₀,hw,_,he⟩ := h.observe_from_rest hv hz hn 1 one_pos
  have ho := odd_motion hw (by positivity) p h₀ (drive_fixed hg c) 1
    (right_mem_Icc.mpr zero_le_one)
  exact (positive_pairing hn).ne (he.symm.trans (orthogonal ho (cosine_turn k p))).symm

end HalfTurn
end SingleControl.Theorems
