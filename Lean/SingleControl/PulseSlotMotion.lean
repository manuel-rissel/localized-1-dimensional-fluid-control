module

public import SingleControl.PulseSlotShift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Physical, passive and lift equations on the same time interval
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 600000

variable {Ω : Set Plane} {s : Slot} {g T : ℝ} {Q W : ℝ → Scalar Ω}
  {P D L F : ℝ → H Ω} {a : ℝ → ℝ} {V H₀ : H Ω} {z ψ : Scalar Ω}

def pre (s : Slot) (Q W : ℝ → Scalar Ω) := W - extend s Q

def diffusion (s : Slot) (L D : ℝ → H Ω) := D - extend s L

def advection (s : Slot) (Q : ℝ → Scalar Ω) (V : H Ω) (P : ℝ → H Ω) :=
  P - extend s (Flux.passive s Q V)

def liftedFlux (s : Slot) (Q : ℝ → Scalar Ω) (V : H Ω) (F D P L : ℝ → H Ω)
    (a : ℝ → ℝ) (H₀ : H Ω) (t : ℝ) :=
  advection s Q V P t - diffusion s L D t + turnField Ω (F t) + deriv a t • H₀

def lifted (s : Slot) (Q W : ℝ → Scalar Ω) (a : ℝ → ℝ) (z : Scalar Ω) (t : ℝ) :=
  pre s Q W t - a t • z

theorem lift_flux (hp : WeakPoisson z ψ H₀) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (T : ℝ) :
    WeakFlux T (fun t => a t • z) (fun t => -(deriv a t • H₀)) := by
  intro q t _
  have he := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := t)
    (fun t _ => ha.differentiable (by simp) t)
    ((ha.continuous_deriv (by simp)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_smul_const,he,
    inner_neg_right,real_inner_smul_right,hp.equation,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right]
  ring

theorem pre_continuous (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hw : ContinuousOn W (Icc 0 T)) (hq : ContinuousOn Q (Flux.times s.stop s.r))
    {R : ℝ → H Ω} (h : PassiveFlux s Q R) :
    ContinuousOn (pre s Q W ∘ shift s g) (Icc 0 (span s g)) :=
  (shift_continuous hz ht hw).sub (shift_continuous hz le_rfl
    (extend_continuous h hq (hz.trans (sub_le_self _ hg))))

private theorem extend_sub (s : Slot) (A B : ℝ → H Ω) (r : ℝ) :
    extend s (A-B) r = extend s A r - extend s B r := by
  by_cases h : r ∈ Flux.times s.stop s.r
  · unfold extend
    rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,Pi.sub_apply]
  unfold extend
  rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,sub_zero]

theorem lifted_motion (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hw : WeakFlux T W (fun t => P t-D t+turnField Ω (F t)))
    (hs : MemLp (fun t => P t-D t+turnField Ω (F t)) 2 (time T))
    (hq : PassiveFlux s Q (Flux.passive s Q V-L))
    (hp : WeakPoisson z ψ H₀) (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    MemLp (liftedFlux s Q V F D P L a H₀ ∘ shift s g) 2 (time (span s g)) ∧
    WeakFlux (span s g) (lifted s Q W a z ∘ shift s g) (liftedFlux s Q V F D P L a H₀ ∘ shift s g) := by
  have hc : MemLp (fun t => -(deriv a t • H₀)) 2 (time T) :=
    ((ha.continuous_deriv (by simp)).smul (continuous_const (y := H₀))).neg.continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hq' := extend_flux hq (hz.trans (sub_le_self _ hg))
  have h₁ := shift_square hz ht hs
  have h₂ := shift_square hz le_rfl (extend_square hq.square s.stop)
  have h₃ := shift_square hz ht hc
  have he : liftedFlux s Q V F D P L a H₀ ∘ shift s g =
      (((fun t => P t-D t+turnField Ω (F t)) ∘ shift s g) -
        extend s (Flux.passive s Q V-L) ∘ shift s g) -
          (fun t => -(deriv a t • H₀)) ∘ shift s g := by
    ext1 t
    simp only [Function.comp_apply,liftedFlux,advection,diffusion,Pi.sub_apply,extend_sub]
    abel
  rw [he]
  exact ⟨(h₁.sub h₂).sub h₃,((shift_flux hz ht hg hw hs).sub
    (shift_flux hz le_rfl hg hq' (extend_square hq.square s.stop)) h₁ h₂).sub
    (shift_flux hz ht hg (lift_flux hp ha T) hc) (h₁.sub h₂) h₃⟩

end SingleControl.Pulse.Cartesian.SlotEnergy
