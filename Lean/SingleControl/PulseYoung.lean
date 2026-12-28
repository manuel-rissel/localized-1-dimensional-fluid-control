module

public import SingleControl.PulseHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Absorbing the active-slot sum

The small multiplier in Young's inequality is chosen independently of
the mesh and the number of active slots. The unfinished slot accounts
for the term proportional to the mesh size times the current energy.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.History
open Set Real Filter Topology MeasureTheory

variable {ι : Type*} {V : Finset ι} {t h γ B C T η : ℝ} {a b M A : ι → ℝ}
  {Z E : ℝ → ℝ}

def cost (V : Finset ι) (A M : ι → ℝ) (h : ℝ) :=
  ∑ i ∈ V, h*(A i*M i+A i+1+h*A i^2)

private lemma young (hη : 0 < η) (x y : ℝ) : x*y ≤ η*x^2 + η⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add,← mul_assoc η η⁻¹,mul_inv_cancel₀ hη.ne']
  nlinarith [sq_nonneg (η*x-y),sq_nonneg (η*x),sq_nonneg y]

theorem cost_bound (A M : ι → ℝ) (V : Finset ι) (hh : 0 < h)
    (hη : 0 < η) (hsmall : h ≤ η) :
    cost V A M h ≤ 3*η*(∑ i ∈ V, h*A i^2) +
      η⁻¹*((∑ i ∈ V, h*M i^2) + ∑ _ ∈ V, h) + ∑ _ ∈ V, h := by
  simp only [cost,Finset.mul_sum,← Finset.sum_add_distrib,mul_add]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hx := young hη (A i) (M i)
  have hy := young hη (A i) 1
  have hz := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (A i))
  linarith [mul_le_mul_of_nonneg_left hx hh.le,mul_le_mul_of_nonneg_left hy hh.le,
    mul_le_mul_of_nonneg_left hz hh.le]

/-- At one time, the active slots have the sampling and following
bounds, and the kinetic inequality has the stated slot cost. -/
def EnergyInequality (ι : Type*) (γ h B C : ℝ) (E Z : ℝ → ℝ) (t : ℝ) :=
  ∃ (V : Finset ι) (a b A M : ι → ℝ), Started V a b γ h t ∧
    (∀ i ∈ V, h*A i^2 ≤ B*(h + ∫ r in pre a γ h i, Z r)) ∧
    (∀ i ∈ V, M i^2 ≤ E (min t (b i))) ∧
    E t ≤ C*(1+(∫ r in Ioc 0 t, E r)+cost V A M h)

theorem absorb (hT : 0 ≤ T) (hγ : 0 < γ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ (ι : Type) (E Z : ℝ → ℝ), ∀ t ∈ Icc (0:ℝ) T, MonotoneOn E (Icc 0 t) →
      (∀ r ∈ Icc 0 t, 0 ≤ E r) → IntegrableOn Z (Ioc 0 t) →
      (∀ r ∈ Ioc 0 t, 0 ≤ Z r) → (∫ r in Ioc 0 t, Z r) ≤ E t →
      EnergyInequality ι γ h B C E Z t → E t ≤ P + Q*(∫ r in Ioc 0 t, E r) := by
  let η := 1/(16*(C*B+1))
  have hη : 0 < η := by unfold η; positivity
  have he : 3*η*C*B ≤ 1/4 := by
    have hd : η*(16*(C*B+1)) = 1 := one_div_mul_cancel (by positivity)
    linarith
  have ht : Tendsto (fun h : ℝ => C*η⁻¹*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul (C*η⁻¹)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨2*C*(1+(3*η*B+η⁻¹+1)*(T/γ)),2*C*(1+η⁻¹*γ⁻¹),by positivity,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη,ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num))] with h hh h₁
  intro ι E Z t ht hmono hn hi hz he' hineq
  obtain ⟨V,a,b,A,M,p,hs,hm,hq⟩ := hineq
  have hc := div_le_div_of_nonneg_right ht.2 hγ.le
  have ha := (p.samples ht.1 hB hi hz he' hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) hB)
  have hm' := p.following hmono hn hm ht.1
  have hv := (p.count ht.1).trans hc
  have hw := (cost_bound A M V hh.1 hη hh.2.le).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add hm' hv) (by positivity))) hv)
  have hu := hq.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hC)
  have he₀ := hn t ⟨ht.1,le_rfl⟩
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right he he₀,mul_le_mul_of_nonneg_right h₁.le he₀]

end SingleControl.Pulse.Cartesian.History
