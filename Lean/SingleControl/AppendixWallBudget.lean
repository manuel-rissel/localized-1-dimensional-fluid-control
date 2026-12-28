module
public import SingleControl.AppendixWallLaw

/-! # Uniform estimates for independently prescribed wall traces -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {Ω Γ : Set Plane} {s : Slot} {T g B C X : ℝ}
  {dom : Domain Ω Γ} {V : H Ω} {F : ℝ → H Ω} {z : Trace Ω} {Q W : ℝ → Scalar Ω}
  {P D L : ℝ → H Ω}

private theorem extend_difference (s : Slot) (A B : ℝ → H Ω) (r : ℝ) :
    extend s (A-B) r = extend s A r - extend s B r := by
  by_cases h : r ∈ Flux.times s.stop s.r
  · unfold SlotEnergy.extend
    rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,Pi.sub_apply]
  unfold SlotEnergy.extend
  rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,sub_zero]

theorem balance_flux (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hw : WeakFlux T W (fun t => P t-D t+turnField Ω (F t)))
    (hs : MemLp (fun t => P t-D t+turnField Ω (F t)) 2 (time T))
    (hq : PassiveFlux s Q (Flux.passive s Q V-L)) (hv : z.Valid T) :
    MemLp (shiftedFlux s Q V F D P L z ∘ shift s g) 2 (time (span s g)) ∧
    WeakFlux (span s g) ((pre s Q W-z.g) ∘ shift s g)
      (shiftedFlux s Q V F D P L z ∘ shift s g) := by
  have hc : MemLp z.dt 2 (time T) :=
    hv.time.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hq' := extend_flux hq (hz.trans (sub_le_self _ hg))
  have h₁ := shift_square hz ht hs
  have h₂ := shift_square hz le_rfl (extend_square hq.square s.stop)
  have h₃ := shift_square hz ht hc
  have he : shiftedFlux s Q V F D P L z ∘ shift s g =
      (((fun t => P t-D t+turnField Ω (F t)) ∘ shift s g) -
        extend s (Flux.passive s Q V-L) ∘ shift s g) - z.dt ∘ shift s g := by
    ext1 t
    simp only [Function.comp_apply,shiftedFlux,advection,diffusion,Pi.sub_apply,extend_difference]
    abel
  rw [he]
  exact ⟨(h₁.sub h₂).sub h₃,((shift_flux hz ht hg hw hs).sub
    (shift_flux hz le_rfl hg hq' (extend_square hq.square s.stop)) h₁ h₂).sub
    (shift_flux hz ht hg hv.derivative hc) (h₁.sub h₂) h₃⟩

def budget (dom : Domain Ω Γ) (V : H Ω) (B C T X : ℝ) :=
  baseCost dom V B C*T+(B*‖V‖)*X

theorem bound_budget (hz : 0 ≤ origin s g) (ht : s.stop ≤ T) (hg : 0 ≤ g)
    (hB : 0 ≤ B) (hm : s.bound ≤ X) :
    (∫ r in Icc 0 (span s g), cost dom V B C (s.signal (shift s g r))) ≤
      budget dom V B C T X := by
  have hs : Flux.times s.stop s.r ⊆ Icc 0 T := Icc_subset_Icc (hz.trans (sub_le_self _ hg)) ht
  have hT := (hs (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).1.trans ht
  have h₁ : IntegrableOn (fun _ => baseCost dom V B C) (Icc (0:ℝ) T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h₂ : IntegrableOn (fun r => B*‖V‖*‖s.signal r‖) (Icc 0 T) :=
    (s.smooth.continuous.norm.integrableOn_Icc).const_mul _
  refine (short_integral (f := fun r => cost dom V B C (s.signal r))
    hz ht hg (h₁.add h₂) (fun _ => cost_nonneg _ _ hB _ _)).trans ?_
  unfold cost budget
  rw [integral_add h₁ h₂,integral_const_mul,abs_signal s T hs,setIntegral_const,
    Real.volume_real_Icc,sub_zero,max_eq_left hT,smul_eq_mul,mul_comm T]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))

theorem background_square (hz : z.Valid T) (hf : MemLp F 2 (time T)) :
    MemLp (background z F) 2 (time T) :=
  (((turnField Ω).comp_memLp' hf).sub (hz.gradient.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _))).sub
      (hz.time.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _))

end SingleControl.AppendixWall
