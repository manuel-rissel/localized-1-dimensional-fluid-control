module

public import SingleControl.PulseRemove
public import PDE.Analysis.MeasureTheory.Lp.Continuous
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The graph velocity and the true jump values
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T Δ K C M : ℝ} {dom : Domain (interior A) Γ}
  {W : ℝ → (Scalar (interior A))} {Q : ι → ℝ → (Scalar (interior A))} {V : (H (interior A))} {Y : ℝ → (H (interior A))}
  {F D P : ℝ → (H (interior A))} {L : ι → ℝ → (H (interior A))}
  {g : ℝ → X (interior A) → ℝ} {G : Load (interior A) T}

theorem remainder_at_stop (hp : Packed T Δ p) (Q : ι → ℝ → (Scalar (interior A)))
    (W : ℝ → (Scalar (interior A))) (i : ι) :
    remainder p Q W (ends p i) = W (ends p i) := by
  have hh (j : ι) : ends p i ∉ (p j).window := by
    intro ht
    have hn : i ≠ j := fun hij => (ne_of_lt ht.2) (congrArg (ends p) hij)
    exact (slot_order hp hn ht.2.le).not_gt ht.1
  rw [remainder,active_off hh,sub_zero]

theorem remainder_graph (dom : Domain (interior A) Γ) (p : ι → Slot)
    (hw : ContinuousOn W (Icc 0 T))
    (hq : ∀ i, ContinuousOn (Q i) (Flux.times (p i).stop (p i).r)) :
    ∃ u : SingleControl.Cone.Rough.V (interior A) T,
      (∀ᵐ t ∂time T, val (interior A) (u t) = recover dom (remainder p Q W t)) ∧
      ∃ L : ℝ, ∀ᵐ t ∂time T, ‖recover dom (remainder p Q W t)‖ ≤ L := by
  have hs (i : ι) : MemLp ((p i).window.indicator (Q i)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr
      ((hq i).memLp_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self)
  have hm : MemLp (active p Q) 2 (time T) :=
    (memLp_finsetSum Finset.univ (f := fun i => (p i).window.indicator (Q i))
      (fun i _ => hs i)).mono_measure Measure.restrict_le_self
  have hz : MemLp (remainder p Q W) 2 (time T) :=
    (hw.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)).sub hm
  let R := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hr := R.comp_memLp' hz
  refine ⟨hr.toLp _,?_,?_⟩
  · filter_upwards [hr.coeFn_toLp] with t ht
    rw [ht]
    rfl
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  choose B hB using (fun i => isCompact_Icc.exists_bound_of_continuousOn (hq i))
  refine ⟨‖recover dom‖*(L+∑ i, |B i|),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine ((recover dom).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hL t ht) ?_)) (norm_nonneg _))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => by
    by_cases h : t ∈ (p i).window
    · rw [indicator_of_mem h]
      exact (hB i t (Ioo_subset_Icc_self h)).trans (le_abs_self _)
    · rw [indicator_of_notMem h,norm_zero]
      exact abs_nonneg _))

open SlotEnergy

theorem prior_end (hp : Packed T Δ p) (i : ι) (hw : ContinuousOn W (Icc 0 T))
    (hq : ContinuousOn (Q i) (Flux.times (p i).stop (p i).r))
    {γ h B : ℝ} (hg : 0 ≤ γ*h)
    (a : Slice dom (p i) (γ*h) B (remainder p Q W) (Q i) Y) :
    remainder p Q W (ends p i) = a.prior (span (p i) (γ*h)) + Q i (ends p i) := by
  let b := span (p i) (γ*h)
  let f := fun r => origin (p i) (γ*h) + r
  have h₁ : MapsTo f (Icc (γ*h) b) (Flux.times (p i).stop (p i).r) := by
    intro r hr
    exact ⟨(Slice.initial_eq (s := p i) (g := γ*h)).symm.trans_le (add_le_add_right hr.1 _),
      (add_le_add_right hr.2 _).trans_eq Slice.stop_eq⟩
  have hf : Continuous f := continuous_const.add continuous_id
  have h₂ := hw.comp hf.continuousOn (h₁.mono_right (slot_in_time hp i))
  have h₃ := (a.lift.old.mono (Icc_subset_Icc_left hg)).add (hq.comp hf.continuousOn h₁)
  have he : EqOn (W ∘ f) (a.prior + Q i ∘ f) (Ioo (γ*h) b) := by
    intro r hr
    have hi : f r ∈ (p i).window := by
      exact ⟨(Slice.initial_eq (s := p i) (g := γ*h)).symm.trans_lt (add_lt_add_right hr.1 _),
        (add_lt_add_right hr.2 _).trans_eq Slice.stop_eq⟩
    rw [Pi.add_apply,a.agrees r ⟨hg.trans_lt hr.1,hr.2⟩,remainder,active_during hp hi]
    exact (sub_add_cancel _ _).symm
  have hb : γ*h < b := lt_add_of_pos_right _ (pow_pos (p i).pos 2)
  have hh := he.of_subset_closure h₂ h₃ Ioo_subset_Icc_self (by rw [closure_Ioo hb.ne])
  have hc := hh (right_mem_Icc.mpr hb.le)
  have hz : f b = ends p i := Slice.stop_eq
  rw [remainder_at_stop hp]
  simpa only [Function.comp_apply,Pi.add_apply,hz] using hc

end SingleControl.Pulse.Cartesian
