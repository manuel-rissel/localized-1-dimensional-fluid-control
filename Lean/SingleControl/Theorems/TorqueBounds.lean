module
public import SingleControl.Theorems.TorqueRamp

/-! # Uniform growth and work on the circular comparison path -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

variable {A B : ℝ} {k : VelocityInterpolation Ω K}

theorem convection_sum (k : VelocityInterpolation Ω K) (dom : Domain Ω Γ)
    (x : X Ω) (U V : Data Ω) (a b : ℝ) :
    convectionForm k x x (state dom (a • U + b • V)) =
      a * convectionForm k x x (state dom U) + b * convectionForm k x x (state dom V) := by
  have he : state dom (a • U + b • V) = a • state dom U + b • state dom V := by
    rw [state,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,map_add,map_smul,map_smul]
    rfl
  rw [he,convectionForm_add_right]
  simp only [convectionForm,Submodule.coe_smul,PiLp.smul_apply,real_inner_smul_left,
    ← Finset.mul_sum,mul_neg]

theorem growth_sum (hu : Dominated dom k A U) (hv : Dominated dom k B V)
    (hν : 0 < ν) {C : ℝ} (hc : |a| * A + |b| * B ≤ C) :
    Growth k ν (2*C) (state dom (a • U + b • V)) := by
  intro x
  rw [convection_sum]
  have h₁ := (le_abs_self (a * convectionForm k x x (state dom U))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _)))
  have h₂ := (le_abs_self (b * convectionForm k x x (state dom V))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hv x) (abs_nonneg _)))
  have h₃ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖val Ω x‖)
  have h₄ := mul_nonneg hν.le (sq_nonneg ‖curl Ω x‖)
  linarith only [h₁,h₂,h₃,h₄]

theorem along_bound (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 h)
    (hm : |m| ≤ M) (hd : |d| ≤ 2*M) : |m + t*(d/h)| ≤ 3*M := by
  have h := abs_add_le m (t*(d/h))
  rw [abs_mul,abs_of_nonneg ht.1,abs_div,abs_of_pos hh] at h
  have h' := mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ |d| / _)
  rw [mul_div_cancel₀ _ hh.ne'] at h'
  linarith only [h,h',hd,hm]

def cost (l M A B : ℝ) := 2*M/l*A + 3*M*B

theorem cost_nonneg (hl : 0 < l) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ cost l M A B := by unfold cost; positivity

theorem growth_line (hu : Dominated dom k A U) (hv : Dominated dom k B V)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l) (hν : l ≤ ν)
    (hh : 0 < h) (hh' : h ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 h)
    (hm : |m| ≤ M) (hd : |d| ≤ 2*M) :
    Growth k ν (2*(cost l M A B / h)) (state dom (line U V ν h d m t)) := by
  have hn := hl.trans_le hν
  have hM := (abs_nonneg _).trans hm
  apply growth_sum hu hv hn
  rw [abs_div,abs_of_pos (mul_pos hn hh),← div_div,le_div_iff₀ hh]
  have h₁ := mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right hd hn.le).trans (div_le_div_of_nonneg_left (by positivity) hl hν)) hA
  have h₂ := mul_le_mul_of_nonneg_right (along_bound hh ht hm hd) hB
  rw [cost,add_mul,mul_right_comm _ A h,div_mul_cancel₀ _ hh.ne']
  exact add_le_add h₁ ((mul_le_of_le_one_right (by positivity) hh').trans h₂)

def loadSize (dom : Domain Ω Γ) (V : Data Ω) (L M : ℝ) :=
  L * (3*M) * ‖curlVelocity dom V.2.2.2‖

theorem Circular.load_bound (p : Circular dom o U V) (hν : 0 < ν) (hn : ν ≤ L)
    (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 h)
    (hm : |m| ≤ M) (hd : |d| ≤ 2*M) :
    ‖required dom ν (line U V ν h d m) (fun _ => (ν * (d/(ν*h))) • V.1) t‖ ≤
      loadSize dom V L M := by
  rw [p.residual,norm_smul,norm_neg,Real.norm_eq_abs,abs_mul,abs_of_pos hν]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hn (along_bound hh ht hm hd)
    (abs_nonneg _) (hν.le.trans hn)) (norm_nonneg _)

end SingleControl.Theorems.Torque
