module
public import SingleControl.ImpulseGeneralCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Subtracting the passive packet before the jump -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough (time)
open SingleControl.Calibration (signedDrift)
open SingleControl.Mesh.Energy (signedAdvection signed_transport cut_sub window_products)
open Planar.FreeControl (sourceMap source_graph lift_derivative continuous_mem)
open SingleControl.AppendixWall (baseCost cost cost_nonneg)
variable {Ω A Γ : Set Plane} {s : Slot} {g T B C R : ℝ} {dom : Domain (interior A) Γ}
  {V : H (interior A)} {a b : ℝ → ℝ} {W Q Z : ℝ → Scalar (interior A)}
  {P G L F : ℝ → H (interior A)} {u : Flow}
variable {r : Background (interior A) T B a F} {old : Scalar (interior A)}

structure LocalData (dom : Domain (interior A) Γ) (s : Slot) (g C : ℝ)
    (V : H (interior A)) (b : ℝ → ℝ) (Q Z : ℝ → Scalar (interior A))
    (L : ℝ → H (interior A)) (r : Background (interior A) T B a F) (u : Flow) : Prop where
  start : 0 ≤ origin s g
  endTime : s.stop ≤ T
  gap : 0 ≤ g
  variation : (∫ t in Icc (origin s g) s.stop, ‖r.d t‖) ≤ B
  radius : s.r ≤ 1
  width : 0 ≤ C
  wind : Wind V
  pulse : Continuous b
  support : Function.support b ⊆ s.window
  budget : (∫ t in Flux.times s.stop s.r, ‖b t‖) ≤ 1
  passive : PassiveFlux s Q (signedDrift b V Q-L)
  gradient : MemLp L 2 (volume.restrict (Flux.times s.stop s.r))
  packet : TimePacket dom s.r C s.stop Q u
  speed : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(a t • V : H (interior A)) x‖ ≤ C

variable (m : Segment dom s g V b Q Z L old r)
  (d : LocalData dom s g C V b Q Z L r u)
include m d

theorem Segment.products :
    MemLp (inserted dom s.stop s.r Q Z (fun t => a t • V)) 2 (time s.stop) ∧
    ∀ᵐ t ∂volume, t ∈ Flux.times s.stop s.r → Flux.Valid dom (Q t) (Z t) (a t • V) := by
  exact window_products m.cont d.packet d.radius d.width r.control d.gap
    m.agrees (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc (d.start.trans (sub_le_self _ d.gap)) d.endTime) d.speed)

theorem Segment.law (hr : B * ‖recover dom‖ ≤ R) :
    ∀ᵐ v ∂time (span s g), let t := shift s g v;
      TransportLaw (pre s Q m.W t-r.z t) (diffusion s L m.G t-r.D t)
        (net dom s Q V F m.G m.P L b r.d t)
        (body F r.D t) (inserted dom s.stop s.r Q Z (fun t => a t • V) t)
        (cost dom V B C (b t) + ‖r.d t‖) R := by
  have hi : ∀ᵐ v ∂time (span s g), shift s g v ∈ Ioo (origin s g) s.stop := by
    apply (shift_measure s g).quasiMeasurePreserving.ae
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,m.graph,m.flux,
    (shift_measure s g).quasiMeasurePreserving.ae (ae_restrict_of_ae (m.products d).2)]
    with v ht hg hflux hv
  have h := signed_transport d.wind d.support hflux hv (m.agrees ht)
  have hi' := Icc_subset_Icc d.start d.endTime (Ioo_subset_Icc_self ht)
  have hw (t) : ‖recover dom (m.W t-pre s Q m.W t)‖^2 ≤ C := by
    rw [pre,Pi.sub_apply,sub_sub_cancel,SlotEnergy.extend]
    by_cases hh : t ∈ Flux.times s.stop s.r
    · rw [indicator_of_mem hh]
      exact (d.packet.physical t hh).kinetic.trans (mul_le_of_le_one_right d.width d.radius)
    rw [indicator_of_notMem hh,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact d.width
  exact transport d.wind (r.lift _ hi') hg (r.amplitude _ hi') (r.value _ hi') (hw _) hr h

theorem Segment.slice :
    ∃ k : Slice dom s g (quota dom V B C T) Z Q (fun t => a t • V),
      k.prior (span s g) = old := by
  let R := quota dom V B C T
  have hR : 0 ≤ R := le_max_left _ _
  have h₁ : B * ‖recover dom‖ ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : B ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : 2*B+2*B^2*T ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h₄ : baseCost dom V B C*T + B*‖V‖*1 + B ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hf : ContinuousOn (pre s Q m.W ∘ shift s g) (Icc 0 (span s g)) :=
    (m.cont.comp (continuous_const.add continuous_id).continuousOn
      (shift_into s g)).sub (shift_continuous d.start le_rfl
        (extend_continuous d.passive d.packet.cont (d.start.trans (sub_le_self _ d.gap))))
  have hm := m.balance d.start d.endTime d.gap d.passive
  have hd := r.toll dom V C d.start d.endTime d.gap d.pulse d.support d.budget d.variation
  let j := shift s g
  refine ⟨⟨pre s Q m.W ∘ j,(pre s Q m.W-r.z) ∘ j,(diffusion s L m.G-r.D) ∘ j,
    net dom s Q V F m.G m.P L b r.d ∘ j,body F r.D ∘ j,
    fun t => cost dom V B C (b (j t)) + ‖r.d (j t)‖,?_,
    ⟨hR,?_,hf,?_,hm.1,?_,m.graph,hm.2,(m.law d h₁).mono (fun _ h => Or.inr h),
      shift_square d.start d.endTime r.body_mem,
      (r.body_budget d.start d.endTime d.gap).trans h₃,
      shift_square d.start le_rfl (m.products d).1,hd.1,?_,hd.2.trans h₄⟩⟩,?_⟩
  · intro t ht
    exact m.agrees ⟨lt_add_of_pos_right _ ht.1,(add_lt_add_right ht.2 _).trans_eq Slice.stop_eq⟩
  · exact hf.sub (shift_continuous d.start d.endTime
      (fun t ht => (r.deriv _ ht).continuousAt.continuousWithinAt))
  · intro t ht
    change ‖pre s Q m.W (j t) - (pre s Q m.W (j t) - r.z (j t))‖ ≤ R
    rw [sub_sub_cancel]
    exact (r.value _ (Icc_subset_Icc d.start d.endTime (shift_into s g ht))).trans h₂
  · exact (m.diff.sub (shift_square d.start d.endTime (extend_square d.gradient T))).sub
      (shift_square d.start d.endTime (continuous_mem r.gradient))
  · exact fun _ _ => add_nonneg (cost_nonneg _ _ r.positive _ _) (norm_nonneg _)
  · change pre s Q m.W (origin s g + span s g) = old
    rw [Slice.stop_eq,m.left]

end SingleControl.ImpulseGeneral
