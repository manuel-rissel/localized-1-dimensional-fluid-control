module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PeriodicData
public import Mathlib.Tactic.Linarith

/-!
# Concatenation of weak energy solutions

We match the L² trace at the joining time. The forces may differ there.
The weak equation, the power and the energy loss are each combined by
splitting the time integral and translating the second interval.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.WeakGluing

open Set MeasureTheory Registry

variable {α β γ : Type*} {ν T S : ℝ}

/-- Concatenation with the left value at the joining time. -/
def join (T : ℝ) (f g : ℝ → α) (t : ℝ) : α :=
  if t ≤ T then f t else g (t-T)

theorem join_left (f g : ℝ → α) {t : ℝ} (ht : t ≤ T) :
    join T f g t = f t := ite_eq_left ht

theorem join_right (f g : ℝ → α) {t : ℝ} (ht : T < t) :
    join T f g t = g (t-T) := ite_eq_right ht.not_ge

theorem join_terminal (T S : ℝ) (hS : 0 < S) (f g : ℝ → α) :
    join T f g (T+S) = g S := by
  rw [join_right f g (lt_add_of_pos_right T hS),add_sub_cancel_left]

theorem join_map (T : ℝ) (p : α → β) (f g : ℝ → α) :
    (fun t => p (join T f g t)) = join T (fun t => p (f t)) (fun t => p (g t)) := by
  funext t
  simp only [join]
  split <;> rfl

theorem join_map₂ (T : ℝ) (p : α → β → γ) (f g : ℝ → α) (h k : ℝ → β) :
    (fun t => p (join T f g t) (join T h k t)) =
      join T (fun t => p (f t) (h t)) (fun t => p (g t) (k t)) := by
  funext t
  simp only [join]
  split <;> rfl

theorem shift_mem {t : ℝ} (ht : T ≤ t) (hb : t ≤ T+S) : t-T ∈ Icc 0 S :=
  ⟨sub_nonneg.mpr ht, sub_le_iff_le_add.mpr (by rwa [add_comm])⟩

theorem join_continuousOn [TopologicalSpace α] (hT : 0 < T) (hS : 0 < S)
    {f g : ℝ → α} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 S))
    (hmatch : g 0 = f T) : ContinuousOn (join T f g) (Icc 0 (T+S)) := by
  rw [← Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hS.le)]
  refine ContinuousOn.union_of_isClosed (hf.congr (fun _ ht => join_left f g ht.2))
    ?_ isClosed_Icc isClosed_Icc
  have hs : Continuous (fun t : ℝ => t-T) := continuous_id.sub continuous_const
  refine (hg.comp hs.continuousOn (fun t ht => shift_mem ht.1 ht.2)).congr ?_
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · rw [join_left f g le_rfl,Function.comp_apply,sub_self,hmatch]
  · exact join_right f g h

theorem join_ae {p : α → Prop} {f g : ℝ → α}
    (hf : ∀ᵐ t ∂volume.restrict (Icc 0 T), p (f t))
    (hg : ∀ᵐ t ∂volume.restrict (Icc 0 S), p (g t)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 (T+S)), p (join T f g t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hf hg ⊢
  have hs := (measurePreserving_sub_right volume T).quasiMeasurePreserving.ae hg
  filter_upwards [hf,hs] with t h₁ h₂ ht
  rcases le_or_gt t T with h | h
  · rw [join_left f g h]
    exact h₁ ⟨ht.1,h⟩
  · rw [join_right f g h]
    exact h₂ (shift_mem h.le ht.2)

section Integrals

variable {X : Type*} [NormedAddCommGroup X] {f g : ℝ → X}

/-- No compatibility condition is needed on the integrands at the join. -/
theorem join_integrableOn (hT : 0 < T) (hS : 0 < S)
    (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 S)) :
    IntegrableOn (join T f g) (Icc 0 (T+S)) := by
  have hs := ((intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hg).comp_sub_right T
  rw [zero_add, add_comm S T] at hs
  have hts : T ≤ T+S := le_add_of_nonneg_right hS.le
  rw [← Icc_union_Ioc_eq_Icc hT.le hts]
  refine (hf.congr_fun (fun _ ht => (join_left f g ht.2).symm) measurableSet_Icc).union ?_
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hts).mp hs).congr_fun
    (fun _ ht => (join_right f g ht.1).symm) measurableSet_Ioc

variable [NormedSpace ℝ X]

theorem join_integral_left (f g : ℝ → X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, join T f g s) = ∫ s in (0 : ℝ)..t, f s :=
  intervalIntegral.integral_congr_Ioo_of_le ht.1
    (fun _ hs => join_left f g (hs.2.le.trans ht.2))

theorem join_integral_right (hT : 0 < T) (hS : 0 < S)
    (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 S))
    {t : ℝ} (ht : t ∈ Icc T (T+S)) :
    (∫ s in (0 : ℝ)..t, join T f g s) =
      (∫ s in (0 : ℝ)..T, f s) + ∫ s in (0 : ℝ)..(t-T), g s := by
  have h := join_integrableOn hT hS hf hg
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    (h.mono_set (Icc_subset_Icc_right (le_add_of_nonneg_right hS.le)))
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (h.mono_set (Icc_subset_Icc hT.le ht.2))
  have he : (∫ s in T..t, join T f g s) = ∫ s in T..t, g (s-T) :=
    intervalIntegral.integral_congr_Ioo_of_le ht.1 (fun _ hs => join_right f g hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
    join_integral_left f g ⟨hT.le,le_rfl⟩, he,
    intervalIntegral.integral_comp_sub_right,sub_self]

end Integrals

variable {u₀ : L2} {h k u v : ℝ → L2}

/-- Splitting the weak momentum equation at T identifies the trace on
the right with the terminal momentum on the left. -/
theorem join_momentum (hT : 0 < T) (hS : 0 < S)
    (hu : Registry.Momentum ν T u h) (hv : Registry.Momentum ν S v k)
    (hmatch : v 0 = u T) :
    Registry.Momentum ν (T+S) (join T u v) (join T h k) := by
  intro φ hφ hd
  obtain ⟨hi,he⟩ := hu φ hφ hd
  obtain ⟨hj,hf⟩ := hv φ hφ hd
  have hmap := join_map₂ T (fun a b => testedRHS ν a b φ) u v h k
  refine ⟨?_,?_⟩
  · rw [hmap]
    exact join_integrableOn hT hS hi hj
  intro t ht
  rw [hmap,join_left u v hT.le]
  rcases le_or_gt t T with hle | hgt
  · rw [join_left u v hle,join_integral_left _ _ ⟨ht.1,hle⟩]
    exact he _ ⟨ht.1,hle⟩
  · rw [join_right u v hgt,join_integral_right hT hS hi hj ⟨hgt.le,ht.2⟩,
      hf _ (shift_mem hgt.le ht.2),hmatch,he _ ⟨hT.le,le_rfl⟩,add_assoc]

/-- Concatenate weak solutions with a common trace. Energy, the pressure-free
momentum equation and the initial condition are all preserved. -/
theorem join_solution (hT : 0 < T) (hS : 0 < S)
    (hu : Solution ν T u₀ h u) (hv : Solution ν S (u T) k v) :
    Solution ν (T+S) u₀ (join T h k) (join T u v) := by
  have hc := join_continuousOn hT hS hu.continuous hv.continuous hv.initial
  have hd := join_map T dissipation u v
  have hp := join_map₂ T pairing h k u v
  refine ⟨(join_left u v hT.le).trans hu.initial, hc, ?_, ?_,
    join_momentum hT hS hu.momentum hv.momentum hv.initial, ?_, ?_, ?_⟩
  · intro t ht
    rcases le_or_gt t T with hle | hgt
    · rw [join_left u v hle]
      exact hu.solenoidal _ ⟨ht.1,hle⟩
    · rw [join_right u v hgt]
      exact hv.solenoidal _ (shift_mem hgt.le ht.2)
  · refine ⟨hc.aestronglyMeasurable measurableSet_Icc,
      join_ae hu.energy_class.2.1 hv.energy_class.2.1, ?_⟩
    rw [join_map T (fun w => hsNorm 1 w ^ 2) u v]
    exact join_integrableOn hT hS hu.energy_class.2.2 hv.energy_class.2.2
  · rw [hd]
    exact join_integrableOn hT hS hu.dissipation_integrable hv.dissipation_integrable
  · rw [hp]
    exact join_integrableOn hT hS hu.power_integrable hv.power_integrable
  · intro t ht
    rw [hd,hp]
    rcases le_or_gt t T with hle | hgt
    · rw [join_left u v hle,join_integral_left _ _ ⟨ht.1,hle⟩,
        join_integral_left _ _ ⟨ht.1,hle⟩]
      exact hu.balance _ ⟨ht.1,hle⟩
    · rw [join_right u v hgt,
        join_integral_right hT hS hu.dissipation_integrable hv.dissipation_integrable
          ⟨hgt.le,ht.2⟩,
        join_integral_right hT hS hu.power_integrable hv.power_integrable ⟨hgt.le,ht.2⟩]
      linarith only [hu.balance T ⟨hT.le,le_rfl⟩,hv.balance _ (shift_mem hgt.le ht.2)]

end ControlFoundations.WeakGluing
