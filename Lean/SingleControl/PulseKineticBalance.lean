module

public import SingleControl.PulseKineticLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# From the integrated pulse equation to the kinetic work identity
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 900000

variable {Ω Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {T Δ : ℝ}
  {u : ℝ → X Ω} {U : ℝ → H Ω} {d : ι → H Ω} {D : ℝ → X Ω →L[ℝ] ℝ}
  {F : ι → ℝ → H Ω}

def pulseRate (D : ℝ → X Ω →L[ℝ] ℝ) (p : ι → Slot) (F : ι → ℝ → H Ω) :=
  D - (dualFlux Ω ∘ pulseField p F)

theorem pulseRate_apply (t : ℝ) (z : X Ω) :
    pulseRate D p F t z = D t z - ⟪pulseField p F t,testGradient z⟫_ℝ := rfl

private theorem corrected_mem {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : G →L[ℝ] E →L[ℝ] ℝ)
    {R : ℝ → E →L[ℝ] ℝ} {W : ℝ → G}
    (hr : MemLp R 2 (time T)) (hw : MemLp W 2 (time T)) :
    MemLp (R - (B ∘ W)) 2 (time T) :=
  hr.sub (B.comp_memLp' hw)

private theorem pulseRate_mem (hd : MemLp D 2 (time T)) (hf : SquareField p F) :
    MemLp (pulseRate D p F) 2 (time T) :=
  corrected_mem (dualFlux Ω) hd (hf.mem T)

private theorem pulseRate_integral (hd : MemLp D 2 (time T)) (hf : SquareField p F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : X Ω) :
    (∫ r in (0:ℝ)..t, pulseRate D p F r z) = (∫ r in Ioc 0 t, D r z) -
      ∑ i, ∫ r in Ioc 0 t ∩ Flux.times (p i).stop (p i).r, ⟪F i r,testGradient z⟫_ℝ := by
  have hm : volume.restrict (Ioc (0:ℝ) t) ≤ time T :=
    Measure.restrict_mono_set _ (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hb := ((eval_memLp z hd).mono_measure hm).integrable (by norm_num)
  have hg := ((hf.mem T).mono_measure hm).integrable (by norm_num)
  simp only [intervalIntegral.integral_of_le ht.1,pulseRate_apply]
  rw [integral_sub hb (Integrable.inner_const hg _),hf.integral]

omit [Fintype ι] in
theorem stops_positive (hp : Packed T Δ p) (i : ι) : 0 < (p i).stop :=
  (hp.afterZero i).trans_lt (sub_lt_self _ (pow_pos (p i).pos 2))

omit [Fintype ι] in
theorem stops_distinct (hp : Packed T Δ p) : Function.Injective fun i => (p i).stop := by
  intro i j h
  by_contra hn
  exact (slot_order hp hn h.le).not_gt
    ((sub_lt_self _ (pow_pos (p j).pos 2)).trans_eq h.symm)

theorem pulse_jump_law (hp : Packed T Δ p) (hd : MemLp D 2 (time T)) (hf : SquareField p F)
    (hu : MemLp u 2 (time T)) (htan : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω)
    (hj : ∀ i, d i ∈ Solenoidal Ω)
    (ha : U =ᵐ[time T] fun t => val Ω (u t))
    (he : ∀ z : X Ω, CoefficientLaw T (fun t => ⟪U t,val Ω z⟫_ℝ) (fun t => D t z) p F
      (testGradient z) (fun i => ⟪d i,val Ω z⟫_ℝ)) :
    JumpLaw T u (pulseRate D p F) U (fun i => (p i).stop) d := by
  refine ⟨hu,pulseRate_mem hd hf,stops_positive hp,stops_distinct hp,htan,hj,ha,?_⟩
  intro t ht z
  have hr := he z t ht
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib] at hr
  rw [real_inner_comm,hr,pulseRate_integral hd hf ht,real_inner_comm _ (U 0),
    arrived,Finset.sum_filter]
  simp_rw [real_inner_comm (val Ω z)]
  abel

end SingleControl.Pulse.Cartesian
