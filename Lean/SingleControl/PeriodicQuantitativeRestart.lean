module
public import SingleControl.PeriodicQuantitativeIntegrated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform constants for comparison after a common restart -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

def close (j : ℕ) (a D : ℝ) (u : Reference ν T) (v : Reference μ T) : Prop :=
  (∀ t ∈ Icc a T, trajectory j u v t ≤ D) ∧
    (∫ t in Icc a T, trajectory (j+1) u v t) ≤ D

theorem density_bound (ha : a ∈ Icc 0 T)
    {u : Reference ν T} {v : Reference μ T}
    (hu : pathSq j a B u) (hv : pathSq j a B v) :
    (∫ s in Icc a T, density j u v s) ≤ B+B := by
  have hs : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  unfold density weight size
  have hi (w : ℝ → SmoothField) (hw : ContinuousOn (fun t => realize (j+1) (w t)) (Icc 0 T)) :
      IntegrableOn (fun t => ‖realize (j+1) (w t)‖ ^ 2) (Icc a T) :=
    ((hw.mono hs).norm.pow 2).integrableOn_Icc
  rw [integral_add (hi u.state (u.state_continuousOn _)) (hi v.state (v.state_continuousOn _))]
  exact add_le_add hu.2 hv.2

theorem path_tail {u : Reference ν T} (h : pathSq j a B u)
    (ha : 0 ≤ a) (hab : a ≤ b) : pathSq j b B u :=
  ⟨fun t ht => h.1 t (Icc_subset_Icc_left hab ht),
   (tail_le hab ((u.state_continuousOn _).mono (Icc_subset_Icc_left ha))).trans h.2⟩

theorem close_tail {u : Reference ν T} {v : Reference μ T} (h : close j a B u v)
    (ha : 0 ≤ a) (hab : a ≤ b) : close j b B u v :=
  ⟨fun t ht => h.1 t (Icc_subset_Icc_left hab ht),
   (setIntegral_mono_set (((cont_trajectory (j+1) u v).mono (Icc_subset_Icc_left ha)).integrableOn_Icc)
     (.of_forall fun _ => sq_nonneg _) (.of_forall (Icc_subset_Icc_left hab))).trans h.2⟩

theorem Comparison.budget (P : Comparison j l L) (_hB : 0 ≤ B)
    (hν : ν ∈ Icc l L) (hμ : μ ∈ Icc l L) (ha : a ∈ Icc 0 T)
    {u : Reference ν T} {v : Reference μ T} (hu : pathSq j a B u) (hv : pathSq j a B v)
    {D : ℝ} (hinit : trajectory j u v a ≤ D) (hf : total j u v ≤ D) (hvis : (ν-μ)^2 ≤ D)
    {t : ℝ} (ht : t ∈ Icc a T) :
    P.E (u.state t - v.state t) + P.d * (∫ s in Icc a t, trajectory (j+1) u v s) ≤
    (Real.exp (T*P.a+P.c*(B+B)) * (P.p + P.r + P.q * (B+B))) * D := by
  have hs : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hF : (∫ s in Icc a T, loadGap j u v s) ≤ D :=
    (setIntegral_mono_set (cont_load j u v).integrableOn_Icc
      (.of_forall fun _ => sq_nonneg _) (.of_forall hs)).trans hf
  have hW := density_bound ha hu hv
  have hW' : 0 ≤ ∫ s in Icc a T, density j u v s := integral_nonneg fun _ => weight_nn j _ _
  have hD := (sq_nonneg _).trans hvis
  have h₀ : size j (u.state a - v.state a) ≤ D := by
    rwa [← gap_eq]
  refine (P.integrated hν hμ ha u v ht).trans ?_
  rw [mul_assoc (Real.exp _),show (P.p + P.r + P.q * (B+B)) * D =
      P.p * D + (P.r * D + P.q * D * (B+B)) from by ring]
  exact mul_le_mul (Real.exp_le_exp.mpr (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_self _ ha.1) P.ha)
    (mul_le_mul_of_nonneg_left hW P.hc)))
    (add_le_add ((P.upper _).trans (mul_le_mul_of_nonneg_left h₀ P.hp))
      (add_le_add (mul_le_mul_of_nonneg_left hF P.hr)
        (mul_le_mul (mul_le_mul_of_nonneg_left hvis P.hq) hW hW' (mul_nonneg P.hq hD))))
    (add_nonneg (P.nonneg _) (add_nonneg
      (mul_nonneg P.hr (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (mul_nonneg P.hq (sq_nonneg _)) hW'))) (Real.exp_pos _).le

theorem compare (j : ℕ) (hl : 0 < l) (hL : 0 < L) (T : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν μ}, ν ∈ Icc l L → μ ∈ Icc l L →
      ∀ {a}, a ∈ Icc 0 T → ∀ (u : Reference ν T) (v : Reference μ T),
        pathSq j a B u → pathSq j a B v →
        ∀ D : ℝ, trajectory j u v a ≤ D → total j u v ≤ D → (ν-μ)^2 ≤ D →
          close j a (C * D) u v := by
  let P := comparison j hl hL
  let K := Real.exp (T*P.a+P.c*(B+B)) * (P.p + P.r + P.q * (B+B))
  refine ⟨max 0 (max (P.k*K) (K/P.d)),le_max_left _ _,?_⟩
  intro ν μ hν hμ a ha u v hu hv D he hf hd
  have hc := (sq_nonneg _).trans hd
  have h (t : ℝ) (ht : t ∈ Icc a T) := P.budget hB hν hμ ha hu hv he hf hd ht
  constructor
  · intro t ht
    have h₀ : P.E (u.state t - v.state t) ≤ K * D :=
      (le_add_of_nonneg_right (mul_nonneg P.hd.le
        (integral_nonneg fun _ => sq_nonneg _))).trans (h t ht)
    rw [trajectory,gap_eq]
    refine (P.lower _).trans ((mul_le_mul_of_nonneg_left h₀ P.hk).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hc
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hc)
    rw [div_mul_eq_mul_div,le_div_iff₀ P.hd,mul_comm]
    exact (le_add_of_nonneg_left (P.nonneg _)).trans (h T (right_mem_Icc.mpr ha.2))

end SingleControl.PeriodicQuantitative
