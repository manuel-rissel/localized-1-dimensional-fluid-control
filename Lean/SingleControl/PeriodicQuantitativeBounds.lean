module
public import SingleControl.PeriodicQuantitativeHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # High-order bounds, including delayed estimates from energy data -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

theorem realize_le {m n : ℕ} (hmn : m ≤ n) (w : SmoothField) :
    ‖realize m w‖ ^ 2 ≤ ‖realize n w‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [lowerNat_realize] using lowerNat_norm_le m n hmn (realize n w)

theorem force_le {m n : ℕ} (hmn : m ≤ n) {ν T : ℝ} (v : Reference ν T) (a : ℝ) :
    (∫ s in Icc a T, ‖realize m (field v.force s)‖ ^ 2) ≤
      ∫ s in Icc a T, ‖realize n (field v.force s)‖ ^ 2 := by
  have hi (k : ℕ) : IntegrableOn (fun s => ‖realize k (field v.force s)‖ ^ 2) (Icc a T) :=
    ((field_contDiff v.force k).continuous.norm.pow 2).integrableOn_Icc
  exact setIntegral_mono_on (hi m) (hi n) measurableSet_Icc (fun _ _ => realize_le hmn _)

theorem tail_le {a b T : ℝ} {w : ℝ → SmoothField} {k : ℕ}
    (hab : a ≤ b) (hc : ContinuousOn (fun s => realize k (w s)) (Icc a T)) :
    (∫ s in Icc b T, ‖realize k (w s)‖ ^ 2) ≤ ∫ s in Icc a T, ‖realize k (w s)‖ ^ 2 := by
  have hi : IntegrableOn (fun s => ‖realize k (w s)‖ ^ 2) (Icc a T) :=
    (hc.norm.pow 2).integrableOn_compact isCompact_Icc
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (Icc_subset_Icc_left hab))


def pathSq (m : ℕ) (a B : ℝ) (v : Reference ν T) : Prop :=
  (∀ t ∈ Icc a T, ‖realize m (v.state t)‖ ^ 2 ≤ B) ∧
    (∫ s in Icc a T, ‖realize (m+1) (v.state s)‖ ^ 2) ≤ B

def forceSq (m : ℕ) (a : ℝ) (v : Reference ν T) :=
  ∫ s in Icc a T, ‖realize (m-1) (field v.force s)‖ ^ 2

theorem immediate (m : ℕ) (hl : 0 < l) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T) (a : ℝ), a ∈ Icc 0 T →
      ‖realize m (v.state a)‖ ^ 2 ≤ M → forceSq m a v ≤ F → pathSq m a B v := by
  induction m with
  | zero => exact l2_bounds (T := T) hl M F
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      exact h1_bounds (T := T) hl M F
    obtain ⟨J,_,hJ⟩ := ih
    obtain ⟨B,hB,h⟩ := high_step (k+1) (by omega) (T := T) hl M F J
    refine ⟨B,hB,?_⟩
    intro ν hν v a ha hv hf
    exact h ν hν v a ha hv hf (hJ ν hν v a ha ((realize_le (Nat.le_succ k) _).trans hv)
      ((force_le (m := k-1) (n := k+1-1) (by omega) v a).trans hf)).2

theorem delayed (m : ℕ) (hl : 0 < l) (hb : b ∈ Ioc 0 T) (M F : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ν, l ≤ ν → ∀ (v : Reference ν T),
      ‖realize 0 (v.state 0)‖ ^ 2 ≤ M → forceSq m 0 v ≤ F → pathSq m b B v := by
  have hT := hb.1.le.trans hb.2
  induction m generalizing b with
  | zero =>
    obtain ⟨B,hB,h⟩ := immediate 0 (T := T) hl M F
    refine ⟨B,hB,?_⟩
    intro ν hν v hv hf
    have h' := h ν hν v 0 ⟨le_rfl,hT⟩ hv hf
    exact ⟨fun t ht => h'.1 t (Icc_subset_Icc_left hb.1.le ht),
      (tail_le hb.1.le (v.state_continuousOn 1)).trans h'.2⟩
  | succ k ih =>
    have ha := half_pos hb.1
    have hab := half_lt_self hb.1
    obtain ⟨J,_,hJ⟩ := ih ⟨ha,hab.le.trans hb.2⟩
    obtain ⟨B,hB,h⟩ := immediate (k+1) (T := T) hl (J/(b-b/2)) F
    refine ⟨B,hB,?_⟩
    intro ν hν v hv hf
    have hj := (hJ ν hν v hv ((force_le (m := k-1) (n := k+1-1) (by omega) v 0).trans hf)).2
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (hab.le.trans hb.2)] at hj
    have hc := (v.state_continuousOn (k+1)).mono (Icc_subset_Icc_left ha.le)
    obtain ⟨s,hs,hsmall⟩ := AveragedEnergyStart.exists_early_controlled_value hab hb.2
      (E := fun s => ‖realize (k+1) (v.state s)‖ ^ 2) (hc.norm.pow 2)
      (fun _ _ => sq_nonneg _) hj
    have hs₀ := ha.le.trans hs.1
    obtain ⟨hsup,hint⟩ := h ν hν v s ⟨hs₀,hs.2.trans hb.2⟩ hsmall
      ((tail_le hs₀ (field_contDiff v.force (k+1-1)).continuous.continuousOn).trans hf)
    exact ⟨fun t ht => hsup t (Icc_subset_Icc_left hs.2 ht),
      (tail_le hs.2 ((v.state_continuousOn _).mono (Icc_subset_Icc_left hs₀))).trans hint⟩

end SingleControl.PeriodicQuantitative
