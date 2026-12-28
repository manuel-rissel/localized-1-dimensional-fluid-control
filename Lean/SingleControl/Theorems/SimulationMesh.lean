module
public import SingleControl.Theorems.AuxiliaryRealization
public import SingleControl.JumpEnergyPeriodic

/-! # Accumulating comparison errors along the exact force mesh -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Simulation
open Set MeasureTheory Auxiliary UniformReturn Increments

variable {a b c s t δ T k A B : ℝ} {m r : ℝ → ℝ}

def cost (m : ℝ → ℝ) (A a b : ℝ) := (∫ t in a..b, m t) + A*(b-a)

theorem cost_add (hm : IntegrableOn m (Icc a c)) (hab : a ≤ b) (hbc : b ≤ c) (A : ℝ) :
    cost m A a c = cost m A a b + cost m A b c := by
  unfold cost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hm.mono_set (Icc_subset_Icc_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr (hm.mono_set (Icc_subset_Icc_left hab)))]
  ring

/-- One estimate, with both costs measured in the physical normalization. -/
def Estimate (m r e d : ℝ) : Prop := 0 ≤ m ∧ 0 ≤ r ∧ d ≤ Real.exp m * (e + r)

theorem Estimate.weaken {m r m' r' e d : ℝ} (h : Estimate m r e d)
    (he : 0 ≤ e) (hm : m ≤ m') (hr : r ≤ r') : Estimate m' r' e d :=
  ⟨h.1.trans hm,h.2.1.trans hr,h.2.2.trans (mul_le_mul (Real.exp_le_exp.mpr hm)
    (add_le_add le_rfl hr) (add_nonneg he h.2.1) (Real.exp_pos _).le)⟩

theorem Estimate.merge {m r m' r' d e f : ℝ} (h : Estimate m r d e)
    (g : Estimate m' r' e f) : Estimate (m + m') (r + r') d f := by
  refine ⟨add_nonneg h.1 g.1,add_nonneg h.2.1 g.2.1,g.2.2.trans ?_⟩
  rw [add_comm m,Real.exp_add,mul_assoc,← add_assoc d, mul_add (Real.exp m)]
  exact mul_le_mul_of_nonneg_left (add_le_add h.2.2
    (le_mul_of_one_le_left g.2.1 (Real.one_le_exp_iff.mpr h.1))) (Real.exp_pos _).le

variable {X R J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace J]
  {P : Clock X R T} {N : Finset ℝ} {D : ℝ → X} {Z : ℝ → C(J,X)}
  {g : Response J X R}

/-- A comparison may choose a different smooth extension on each open
piece cut out by the old jumps. The targets at nodes are right limits. -/
theorem follow (h : Mesh P N δ D Z a b g) (j : J) (q : R) (y : ℝ → X)
    (hm : IntegrableOn m (Icc a b)) (hr : IntegrableOn r (Icc a b))
    (cell : ∀ s t, a ≤ s → t ≤ b → Window T s t → t-s < δ →
      (∀ z ∈ N, z ∉ Ioo s t) → ∀ x : X,
      Estimate (cost m A s t) (cost r B s t) (k * dist x (y s))
        (k * dist (P.idle s t q x + ((∫ u in s..t, D u) + node N Z t j)) (y t))) :
    ∀ x, Estimate (cost m A a b) (cost r B a b) (k * dist x (y a))
        (k * dist (g j q x) (y b)) := by
  induction h with
  | cell hw hd hn => exact cell _ _ le_rfl le_rfl hw hd hn
  | @append a b c f g hf hg ih ik =>
    have hab := hf.window.2.1.le
    have hbc := hg.window.2.1.le
    have h₁ := ih (hm.mono_set (Icc_subset_Icc_right hbc)) (hr.mono_set (Icc_subset_Icc_right hbc))
      (fun s t hs ht => cell s t hs (ht.trans hbc))
    have h₂ := ik (hm.mono_set (Icc_subset_Icc_left hab)) (hr.mono_set (Icc_subset_Icc_left hab))
      (fun s t hs ht => cell s t (hab.trans hs) ht)
    intro x
    rw [cost_add hm hab hbc,cost_add hr hab hbc]
    exact (h₁ x).merge (h₂ _)

end SingleControl.Theorems.Simulation
