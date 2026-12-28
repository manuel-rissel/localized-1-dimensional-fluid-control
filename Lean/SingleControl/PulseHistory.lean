module

public import SingleControl.PulseJumpMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Samples before and after the active slots

At a fixed time, every started slot has its preceding gap available.
The following interval is available for all but possibly one. The
energy majorant is allowed to jump.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.History
open Set Real Filter Topology MeasureTheory

variable {ι : Type*} {V : Finset ι} {t h γ B : ℝ} {a b M A : ι → ℝ}
  {Z E : ℝ → ℝ}

def pre (a : ι → ℝ) (γ h : ℝ) (i : ι) := Ioc (a i-γ*h) (a i)

def post (b : ι → ℝ) (γ h : ℝ) (i : ι) := Ioc (b i) (b i+γ*h)

structure Started (V : Finset ι) (a b : ι → ℝ) (γ h t : ℝ) : Prop where
  gap : 0 < γ
  step : 0 < h
  first : ∀ i ∈ V, 0 ≤ a i-γ*h
  started : ∀ i ∈ V, a i ≤ t
  order : ∀ i ∈ V, a i ≤ b i
  separate : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → b i + γ*h ≤ a j ∨ b j + γ*h ≤ a i

lemma disjoint_integrals {X : ι → Set ℝ} (hi : IntegrableOn Z (Ioc 0 t))
    (hn : ∀ r ∈ Ioc 0 t, 0 ≤ Z r) (hm : ∀ i ∈ V, MeasurableSet (X i))
    (hs : ∀ i ∈ V, X i ⊆ Ioc 0 t) (hd : (V : Set ι).Pairwise (Function.onFun Disjoint X)) :
    (∑ i ∈ V, ∫ r in X i, Z r) ≤ ∫ r in Ioc 0 t, Z r := by
  have hsub : (⋃ i ∈ V, X i) ⊆ Ioc 0 t := iUnion₂_subset hs
  rw [← integral_biUnion_finset V hm hd (fun i h => hi.mono_set (hs i h))]
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioc).mono hn)
    (Eventually.of_forall fun _ => @hsub _)

namespace Started
variable (p : Started V a b γ h t)
include p

theorem precede (hi : IntegrableOn Z (Ioc 0 t)) (hn : ∀ r ∈ Ioc 0 t, 0 ≤ Z r) :
    (∑ i ∈ V, ∫ r in pre a γ h i, Z r) ≤ ∫ r in Ioc 0 t, Z r := by
  refine disjoint_integrals hi hn (fun _ _ => measurableSet_Ioc)
    (fun i h => Ioc_subset_Ioc (p.first i h) (p.started i h)) ?_
  intro i hi j hj hn
  change Disjoint (Ioc (a i-γ*h) (a i)) (Ioc (a j-γ*h) (a j))
  rw [Ioc_disjoint_Ioc]
  rcases p.separate i hi j hj hn with he|he
  · exact (min_le_left _ _).trans (le_max_of_le_right (by linarith [p.order i hi]))
  · exact (min_le_right _ _).trans (le_max_of_le_left (by linarith [p.order j hj]))

theorem count (ht : 0 ≤ t) : (∑ _ ∈ V, h) ≤ t / γ := by
  have he := p.precede (Z := fun _ => 1) (integrableOn_const (by simp)) (fun _ _ => zero_le_one)
  have hh := mul_pos p.gap p.step
  simp only [pre,setIntegral_const,volume_real_Ioc,sub_sub_cancel,max_eq_left hh.le,
    sub_zero,max_eq_left ht,smul_eq_mul,mul_one] at he
  rw [le_div_iff₀ p.gap,mul_comm,Finset.mul_sum]
  exact he

theorem samples (ht : 0 ≤ t) (hB : 0 ≤ B) (hi : IntegrableOn Z (Ioc 0 t))
    (hn : ∀ r ∈ Ioc 0 t, 0 ≤ Z r) (he : (∫ r in Ioc 0 t, Z r) ≤ E t)
    (hs : ∀ i ∈ V, h * A i ^ 2 ≤ B * (h + ∫ r in pre a γ h i, Z r)) :
    (∑ i ∈ V, h * A i ^ 2) ≤ B * (t/γ + E t) := by
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (p.count ht) ((p.precede hi hn).trans he)) hB

theorem following (he : MonotoneOn E (Icc 0 t)) (hn : ∀ r ∈ Icc 0 t, 0 ≤ E r)
    (hm : ∀ i ∈ V, M i ^ 2 ≤ E (min t (b i))) (ht : 0 ≤ t) :
    (∑ i ∈ V, h * M i ^ 2) ≤ (∫ r in Ioc 0 t, E r)/γ + h*E t := by
  let W := V.filter (fun i => b i+γ*h ≤ t)
  let R := V.filter (fun i => ¬ b i+γ*h ≤ t)
  have hi := (he.integrableOn_isCompact (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hh := mul_pos p.gap p.step
  have hb (i : ι) (hi : i ∈ V) : 0 ≤ b i := by linarith [p.first i hi,p.order i hi]
  have hw (i) (hi : i ∈ W) : post b γ h i ⊆ Ioc 0 t := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Ioc_subset_Ioc (hb i h₁) h₂
  have hd : (W : Set ι).Pairwise (Function.onFun Disjoint (post b γ h)) := by
    intro i hi j hj hne
    have h₁ := (Finset.mem_filter.mp hi).1
    have h₂ := (Finset.mem_filter.mp hj).1
    change Disjoint (Ioc (b i) (b i+γ*h)) (Ioc (b j) (b j+γ*h))
    rw [Ioc_disjoint_Ioc]
    rcases p.separate i h₁ j h₂ hne with he|he
    · exact (min_le_left _ _).trans (le_max_of_le_right (he.trans (p.order j h₂)))
    · exact (min_le_right _ _).trans (le_max_of_le_left (he.trans (p.order i h₁)))
  have hW : (∑ i ∈ W, h*M i^2) ≤ (∫ r in Ioc 0 t, E r)/γ := by
    rw [le_div_iff₀ p.gap,Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) (disjoint_integrals hi
      (fun r hr => hn r (Ioc_subset_Icc_self hr)) (fun _ _ => measurableSet_Ioc) hw hd)
    intro i hi'
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi'
    have h₃ : b i ≤ t := by linarith
    have hl := hm i h₁
    rw [min_eq_right h₃] at hl
    have hc : IntegrableOn (fun _ => M i^2) (post b γ h i) := integrableOn_const (by simp [post])
    have hq := setIntegral_mono_on hc (hi.mono_set (hw i hi')) measurableSet_Ioc (fun r hr =>
      hl.trans (he ⟨hb i h₁,h₃⟩ (Ioc_subset_Icc_self (hw i hi' hr)) hr.1.le))
    rw [post,setIntegral_const,volume_real_Ioc,add_sub_cancel_left,max_eq_left hh.le,smul_eq_mul] at hq
    linarith
  have hR : (∑ i ∈ R, h*M i^2) ≤ h*E t := by
    have hcard : R.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      obtain ⟨h₁,h₁'⟩ := Finset.mem_filter.mp hi
      obtain ⟨h₂,h₂'⟩ := Finset.mem_filter.mp hj
      by_contra hne
      exact (p.separate i h₁ j h₂ hne).elim
        (fun h => h₁' (h.trans (p.started j h₂))) (fun h => h₂' (h.trans (p.started i h₁)))
    refine (Finset.sum_le_card_nsmul R _ (h*E t) ?_).trans ?_
    · intro i h
      have hv := (Finset.mem_filter.mp h).1
      exact mul_le_mul_of_nonneg_left ((hm i hv).trans
        (he ⟨le_min ht (hb i hv),min_le_left _ _⟩ ⟨ht,le_rfl⟩ (min_le_left _ _))) p.step.le
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg p.step.le (hn _ ⟨ht,le_rfl⟩))
        (by exact_mod_cast hcard)
  rw [← Finset.sum_filter_add_sum_filter_not V (fun i => b i+γ*h ≤ t)]
  exact add_le_add hW hR

end Started
end SingleControl.Pulse.Cartesian.History
