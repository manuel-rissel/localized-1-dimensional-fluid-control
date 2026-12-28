module
public import SingleControl.ImpulseGeneralFine
public import SingleControl.CalibrationDualSamples
public import SingleControl.MeshFinalGrid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The scalar value before the jump is the left limit of the tested auxiliary velocity -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Calibration (Grid derivative weighted integrated signedSamples)
variable {β : ℝ} {q : Cut dom T T γ h β C p l G P}

theorem jump_left {u : ℝ → X Ω} {U : ℝ → H Ω}
    {d : ι → H Ω} {τ : ι → ℝ} {F : ℝ → X Ω →L[ℝ] ℝ}
    (law : JumpLaw T u F U τ d) (i : ι) (hi : τ i ≤ T) (z : X Ω) :
    Tendsto (fun t => ⟪val Ω z,U t⟫_ℝ) (𝓝[<] (τ i)) (𝓝 ⟪val Ω z,U (τ i)-d i⟫_ℝ) := by
  classical
  have he : ∀ᶠ t in 𝓝[<] (τ i), arrived τ t = (arrived τ (τ i)).erase i := by
    have hh : ∀ᶠ t in 𝓝[<] (τ i), ∀ j, τ j < τ i → τ j ≤ t := by
      refine eventually_all.mpr fun j => ?_
      by_cases h : τ j < τ i
      · filter_upwards [Ioo_mem_nhdsLT h] with t ht using fun _ => ht.1.le
      exact Eventually.of_forall fun _ ht => (h ht).elim
    filter_upwards [hh,self_mem_nhdsWithin] with t ht h
    change t < τ i at h
    ext j
    rw [mem_arrived,Finset.mem_erase,mem_arrived]
    exact ⟨fun e => ⟨fun eq => (e.trans_lt h).ne (congrArg τ eq),(e.trans_lt h).le⟩,
      fun e => ht j (lt_of_le_of_ne e.2 fun h => e.1 (law.separate h))⟩
  have ha := law.positive i
  have hc : ContinuousOn (fun t => ∫ r in (0:ℝ)..t, F r z) (Icc 0 T) := by
    have hf : IntegrableOn (fun r => F r z) (Icc 0 T) :=
      (eval_memLp z law.load).integrable (by norm_num)
    rw [← uIcc_of_le (ha.le.trans hi)] at hf ⊢
    exact intervalIntegral.continuousOn_primitive_interval hf
  have ht : Tendsto (fun t => ∫ r in (0:ℝ)..t, F r z) (𝓝[<] (τ i))
      (𝓝 (∫ r in (0:ℝ)..τ i, F r z)) := by
    apply (hc _ ⟨ha.le,hi⟩).tendsto.mono_left
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT ha] with t h using ⟨h.1.le,h.2.le.trans hi⟩
  have hq := ht.add_const (⟪val Ω z,U 0⟫_ℝ +
    ∑ j ∈ (arrived τ (τ i)).erase i, ⟪val Ω z,d j⟫_ℝ)
  rw [inner_sub_right,law.law (τ i) ⟨ha.le,hi⟩ z,
    ← Finset.add_sum_erase _ _ (mem_arrived.mpr (le_refl (τ i)))]
  convert hq.congr' _ using 2
  · abel
  · filter_upwards [he,Ioo_mem_nhdsLT ha] with t h e
    rw [law.law t ⟨e.1.le,e.2.le.trans hi⟩,h]

def observe (q : Cut dom T T γ h β C p l G P) (w : Scalar (interior A)) (r : ℝ) :=
  -⟪Calibration.without dom p q.Q q.U r,recover dom w⟫_ℝ

theorem grid_left {Z : ℝ → Scalar Ω} {dom : Domain Ω Γ} {l : VelocityInterpolation Ω K}
    {G : Load Ω T} {v : V Ω T}
    (k : Grid dom T T γ h β D p Z l G v) (w : Scalar Ω) (i : ι) (t : ℝ) :
    Tendsto (cut t (fun r => -⟪k.U r,recover dom w⟫_ℝ)) (𝓝[<] (p i).stop)
      (𝓝 (if (p i).stop ≤ t then ⟪k.old i,potentialMap dom w⟫_ℝ else 0)) := by
  apply Calibration.cut_left
  have hi : ends p i ≤ T :=
    (slot_in_time k.packed i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  have ht := jump_left k.balance i hi (reconstruction dom.curl_bijective w)
  rw [Grid.increment,k.outgoing,sub_sub_cancel] at ht
  change Tendsto (fun r => ⟪recover dom w,k.U r⟫_ℝ) _
    (𝓝 ⟪recover dom w,recover dom (k.old i)⟫_ℝ) at ht
  rw [real_inner_comm,potential_pairing]
  exact ht.neg.congr' (Eventually.of_forall fun _ => congrArg Neg.neg (real_inner_comm _ _))

theorem observe_left (a : Prepared q D L N) (w : Scalar (interior A)) (i : ι) (t : ℝ) :
    Tendsto (cut t (observe q w)) (𝓝[<] (p i).stop)
      (𝓝 (if (p i).stop ≤ t then ⟪q.old i,potentialMap dom w⟫_ℝ else 0)) := by
  exact grid_left (Cut.grid a.control a.width a.small) w i t

end SingleControl.ImpulseGeneral
