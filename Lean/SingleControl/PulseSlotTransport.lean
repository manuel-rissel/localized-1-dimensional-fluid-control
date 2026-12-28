module

public import SingleControl.PulseSlotIsolated
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Advection of the reduced state, including the adjacent empty interval
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 750000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ t C M : ℝ} {dom : Domain (interior A) Γ}
  {Q : ι → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {R L : ι → ℝ → H (interior A)} {a : ℝ → ℝ} {V : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Flow}

def spill (dom : Domain (interior A) Γ) (p : ι → Slot) (i : ι)
    (Q : ι → ℝ → Scalar (interior A)) (W : ℝ → Scalar (interior A))
    (a : ℝ → ℝ) (V : H (interior A)) :=
  inserted dom (p i).stop (p i).r (Q i) (remainder p Q W) (fun r => a r • V)

theorem slot_products (hp : Packed T Δ p) (hw : ContinuousOn W (Icc 0 T))
    (hq : TimePacket dom (p i).r C (p i).stop (Q i) u) (hr : (p i).r ≤ 1)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : Continuous a)
    (hy : ∀ᵐ s ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(a s • V : H (interior A)) x‖ ≤ M) :
    MemLp (spill dom p i Q W a V) 2 (time T) ∧
    ∀ᵐ t ∂time T, t ∈ Flux.times (p i).stop (p i).r →
      Flux.Valid dom (Q i t) (remainder p Q W t) (a t • V) := by
  have hi := slot_in_time hp i
  have h := (hw.mono hi).sub hq.cont
  obtain ⟨S,hs⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  have he : W-Q i =ᵐ[volume.restrict (Flux.times (p i).stop (p i).r)] remainder p Q W := by
    rw [Flux.times,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Pi.sub_apply,remainder,active_during hp (show r ∈ (p i).window from hr)]
  have hz := (h.aestronglyMeasurable measurableSet_Icc).congr he
  obtain ⟨_,_,hf⟩ := Flux.nonlinear dom C M hc hm
  have hh := hf _ _ (p i).pos hr _ _ hq (fun s => a s • V)
    (ha.smul continuous_const).aestronglyMeasurable (ae_restrict_of_ae_restrict_of_subset hi hy)
    |S| (abs_nonneg _) _ hz (by
      filter_upwards [he,ae_restrict_mem measurableSet_Icc] with r hr ht
      exact (congrArg norm hr.symm).trans_le ((hs r ht).trans (le_abs_self _)))
  exact ⟨extend_square (s := p i) hh.square T,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp hh.valid)⟩

theorem Isolated.transport (hs : Isolated p i g) (hp : Packed T Δ p) (hV : Wind V)
    (ha : Flux.Advects dom (W t) (a t • V) V (train p t) (P t))
    (hv : t ∈ Flux.times (p i).stop (p i).r →
      Flux.Valid dom (Q i t) (remainder p Q W t) (a t • V))
    (ht : t ∈ Ioo (origin (p i) g) (p i).stop)
    (ho : t ∈ Flux.times (p i).stop (p i).r ↔ t ∈ (p i).window) :
    ‖recover dom (W t - remainder p Q W t)‖^2 =
      ‖recover dom (extend (p i) (Q i) t)‖^2 ∧
    Transports (remainder p Q W t) (air dom (W t) V (a t+(p i).signal t))
      (advection (p i) (Q i) V P t - spill dom p i Q W a V t) := by
  rw [hs.signal hp ht] at ha
  rw [advection,Pi.sub_apply,spill,inserted,extend,extend]
  by_cases hh : t ∈ (p i).window
  · have hw : W t = remainder p Q W t + Q i t := by
      rw [remainder,active_during hp hh,sub_add_cancel]
    rw [indicator_of_mem (ho.mpr hh),indicator_of_mem (ho.mpr hh),indicator_of_mem (ho.mpr hh)]
    exact ⟨by rw [sub_eq_of_eq_add' hw],during hV hw ha (hv (ho.mpr hh))⟩
  have h₀ : (p i).signal t = 0 :=
    Function.notMem_support.mp (fun h => hh ((p i).support (subset_tsupport _ h)))
  rw [h₀] at ha
  rw [indicator_of_notMem (mt ho.mp hh),indicator_of_notMem (mt ho.mp hh),
    indicator_of_notMem (mt ho.mp hh),remainder,active_off (hs.outside ht hh),
    sub_zero,sub_self,h₀,sub_zero]
  exact ⟨rfl,SlotEnergy.outside ha⟩

end SingleControl.Pulse.Cartesian.SlotEnergy
