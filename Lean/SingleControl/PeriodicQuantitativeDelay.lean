module
public import SingleControl.PeriodicQuantitativeRestart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Smooth stability from energy data by delay induction -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

variable {k : ℕ}

def admissible (j k : ℕ) (M : ℝ) (u : Reference ν T) : Prop :=
  size k (u.state 0) ≤ M ∧ forceSq j 0 u ≤ M

def within (j k : ℕ) (b l L M C T : ℝ) : Prop :=
  ∀ {ν μ}, ν ∈ Icc l L → μ ∈ Icc l L →
    ∀ (u : Reference ν T) (v : Reference μ T),
      admissible j k M u → admissible j k M v →
      ∀ D : ℝ, trajectory k u v 0 ≤ D → total j u v ≤ D → (ν-μ)^2 ≤ D →
        close j b (C * D) u v

theorem now (j : ℕ) (hl : 0 < l) (hL : 0 < L) (hT : 0 ≤ T) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ within j j 0 l L M C T := by
  obtain ⟨B,hB,h⟩ := immediate j (T := T) hl M M
  obtain ⟨C,hC,hc⟩ := compare j hl hL T hB
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  exact ⟨C,hC,fun hν hμ u v hu hv => hc hν hμ h₀ u v
    (h _ hν.1 u 0 h₀ hu.1 hu.2) (h _ hμ.1 v 0 h₀ hv.1 hv.2)⟩

theorem total_le {i j : ℕ} (h : i ≤ j) (u : Reference ν T) (v : Reference μ T) :
    total i u v ≤ total j u v := by
  refine setIntegral_mono_on (cont_load i u v).integrableOn_Icc (cont_load j u v).integrableOn_Icc
    measurableSet_Icc (fun t _ => ?_)
  rw [loadGap,loadGap,gap_eq,gap_eq]
  exact realize_le (Nat.sub_le_sub_right h 1) _

theorem later (j : ℕ) (hl : 0 < l) (hL : 0 < L) (hb : b ∈ Ioc 0 T) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ within j 0 b l L M C T := by
  have hT := hb.1.le.trans hb.2
  induction j generalizing b with
  | zero =>
    obtain ⟨C,hC,h⟩ := now 0 hl hL hT M
    exact ⟨C,hC,fun hν hμ u v hu hv D he hf hd =>
      close_tail (h hν hμ u v hu hv D he hf hd) le_rfl hb.1.le⟩
  | succ j ih =>
    have ha := half_pos hb.1
    have hab := half_lt_self hb.1
    have ha' : b/2 ∈ Ioc 0 T := ⟨ha,hab.le.trans hb.2⟩
    obtain ⟨J,hJ,h⟩ := ih ha'
    obtain ⟨B,hB,hbound⟩ := delayed (j+1) hl ha' M M
    obtain ⟨C,hC,hc⟩ := compare (j+1) hl hL T hB
    let K := 1 + J / (b-b/2)
    have hp := sub_pos.mpr hab
    have hk : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hJ hp.le)
    refine ⟨C*K,mul_nonneg hC (zero_le_one.trans hk),?_⟩
    intro ν μ hν hμ u v hu hv D he hf hd
    have hD := (sq_nonneg _).trans hd
    have hd' := le_mul_of_one_le_left hD hk
    have hlo := h hν hμ u v
      ⟨hu.1,(force_le (Nat.sub_le_sub_right (Nat.le_succ j) 1) u 0).trans hu.2⟩
      ⟨hv.1,(force_le (Nat.sub_le_sub_right (Nat.le_succ j) 1) v 0).trans hv.2⟩
      D he ((total_le (Nat.le_succ j) u v).trans hf) hd
    have hi := hlo.2
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha'.2] at hi
    obtain ⟨s,hs,hsmall⟩ := AveragedEnergyStart.exists_early_controlled_value hab hb.2
      ((cont_trajectory (j+1) u v).mono (Icc_subset_Icc_left ha.le))
      (fun _ _ => sq_nonneg _) hi
    have hs₀ := ha.le.trans hs.1
    have hs' : s ∈ Icc 0 T := ⟨hs₀,hs.2.trans hb.2⟩
    have h₀ : trajectory (j+1) u v s ≤ K*D := by
      refine hsmall.trans ?_
      dsimp only [K]
      rw [add_mul,div_mul_eq_mul_div]
      exact le_add_of_nonneg_left (by positivity)
    rw [mul_assoc]
    exact close_tail (hc hν hμ hs' u v
      (path_tail (hbound _ hν.1 u hu.1 hu.2) ha.le hs.1)
      (path_tail (hbound _ hμ.1 v hv.1 hv.2) ha.le hs.1)
      _ h₀ (hf.trans hd') (hd.trans hd')) hs₀ hs.2

theorem smooth_bounds (j k : ℕ) (hl : 0 < l) (hL : 0 < L) (hb : b ∈ Icc 0 T)
    (hk : (b = 0 ∧ k = j) ∨ (0 < b ∧ k = 0)) (M : ℝ) :
    (∃ B, 0 ≤ B ∧ ∀ {ν}, ν ∈ Icc l L → ∀ u : Reference ν T,
      admissible j k M u → pathSq j b B u) ∧
    (∃ C, 0 ≤ C ∧ within j k b l L M C T) := by
  rcases hk with ⟨rfl,hkj⟩|⟨hp,rfl⟩
  · subst k
    obtain ⟨B,hB,h⟩ := immediate j (T := T) hl M M
    exact ⟨⟨B,hB,fun hν u hu => h _ hν.1 u 0 hb hu.1 hu.2⟩,now j hl hL hb.2 M⟩
  · obtain ⟨B,hB,h⟩ := delayed j (T := T) hl (b := b) ⟨hp,hb.2⟩ M M
    exact ⟨⟨B,hB,fun hν u hu => h _ hν.1 u hu.1 hu.2⟩,later j hl hL ⟨hp,hb.2⟩ M⟩

end SingleControl.PeriodicQuantitative
