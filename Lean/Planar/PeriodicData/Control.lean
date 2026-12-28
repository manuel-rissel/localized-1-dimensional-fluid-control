module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.PeriodicData.Endpoint
public import Planar.FreeControl.Convergence

/-! # Regularisation and continuous control dependence on the torus -/

@[expose] public noncomputable section
namespace Planar.PeriodicData
open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open ControlFoundations.SobolevObservations (forget)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

variable {m j : ℕ} {ν T s t b : ℝ} {f g : ℝ → L2}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {P : Type*} [MetricSpace P] {x : P → L2} {F : P → ℝ → L2}

open Planar.FreeControl
open scoped ComplexConjugate

/-- Positive-time smoothing for every order in the data range. At
order zero use the continuous inclusion into the energy space. -/
theorem lemma_3_2_i (hj : 1 ≤ j) (hm : j ≤ m) (hν : 0 < ν)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (hf : MemL2Hs (m-1) T f) (hr : ∀ᵐ t ∂τ, IsReal (f t)) :
    ∃ A : C(Energy,Strong j), Continuous (fun x => (A x).val.val) ∧
      ∀ x, (∃ u, Solution ν (t-s) x.val (fun r => f (s+r)) u) ∧
        ∀ u, Solution ν (t-s) x.val (fun r => f (s+r)) u → (A x).val.val = u (t-s) := by
  have he : s+(t-s) ≤ T := by linarith
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ) (Icc_subset_Icc hs he)
  have hg := ForceCost.shift_mem hf hs he
  have hR := (ForceCost.translate s (t-s)).quasiMeasurePreserving.ae (hr.filter_mono (ae_mono hμ))
  let F (_ : Energy) (r : ℝ) := f (s+r)
  have hd (x : Energy) : Data m (t-s) x.val (F x) := ⟨x.property,hg,hR⟩
  have hc : ContinuousForce m (t-s) F := by
    intro p y _
    have hz : hsNorm (m-1) 0 = 0 := by
      simpa using SobolevObservations.hsNorm_eq (m-1) 0
    simp [F,hz]
  obtain ⟨A,hA⟩ := endpoint hj hm hν (sub_pos.mpr hst) le_rfl hd continuous_subtype_val hc
  exact ⟨A,(forget j).continuous.comp (continuous_subtype_val.comp A.continuous),hA⟩

variable {η : P → ℝ → SobolevObservations.H (m-1)}

def total (f : ℝ → L2) (η : P → ℝ → SobolevObservations.H (m-1)) (p : P) (t : ℝ) : L2 :=
  f t + forget (m-1) (η p t)

theorem real_add {a b : L2} (ha : IsReal a) (hb : IsReal b) : IsReal (a+b) := by
  intro i
  filter_upwards [Lp.coeFn_add (a i) (b i),ha i,hb i] with q h h₁ h₂
  change conj ((a i + b i) q) = (a i + b i) q
  rw [h,Pi.add_apply,map_add,h₁,h₂]

theorem data_add {y : L2} (h : Data m T y f)
    (hc : Continuous (fun z : P × ℝ => η z.1 z.2))
    (hr : ∀ p t, IsReal (η p t).val) (p : P) : Data m T y (total (m := m) f η p) := by
  obtain ⟨w,hw,he⟩ := ForceBochner.memL2Hs_iff.mp h.2.1
  have ha : Continuous (η p) := hc.comp ((continuous_const (y := p)).prodMk continuous_id)
  refine ⟨h.1,ForceBochner.memL2Hs_iff.mpr ⟨w+η p,hw.add (continuous_mem ha.continuousOn),?_⟩,?_⟩
  · filter_upwards [he] with t ht
    exact congrArg (fun a : L2 => a+forget (m-1) (η p t)) ht
  filter_upwards [h.2.2] with t ht using real_add ht (hr p t)

theorem continuous_total (f : ℝ → L2)
    (hc : Continuous (fun z : P × ℝ => η z.1 z.2)) :
    ContinuousForce m T (total (m := m) f η) := by
  intro p a ha
  have hj (q) : ContinuousOn (η q) (Icc 0 T) :=
    (hc.comp ((continuous_const (y := q)).prodMk continuous_id)).continuousOn
  have hi := l2_uniform (hj p) (fun n => hj (a n)) (joint_limit (a := η) hc ha)
  have he (q : P) (t : ℝ) :
      hsNorm (m-1) (total (m := m) f η q t-total (m := m) f η p t) =
        period * ‖η q t-η p t‖ := by
    rw [total,total,add_sub_add_left_eq_sub]
    rw [← map_sub,SobolevObservations.hsNorm_eq]
  unfold L2limit at hi
  simp_rw [he,mul_pow,integral_const_mul]
  simpa using hi.const_mul (period^2)

/-- Fixed-time continuity with arbitrary continuous changes of a
strong spatial control. Compact support in the control interval is
unnecessary for this implication. -/
theorem lemma_3_2_iii {y : L2} (h : Data m T y f) (hm : 1 ≤ m)
    (hν : 0 < ν) (hb : 0 < b) (hT : b ≤ T)
    (hc : Continuous (fun z : P × ℝ => η z.1 z.2)) (hr : ∀ p t, IsReal (η p t).val) :
    ∃ A : C(P,L2), ∀ p, (∃ u, Solution ν T y (total (m := m) f η p) u) ∧
      ∀ u, Solution ν T y (total (m := m) f η p) u → A p = u b := by
  obtain ⟨A,hA⟩ := endpoint le_rfl hm hν hb hT (data_add h hc hr) continuous_const
    (continuous_total (m := m) f hc)
  exact ⟨⟨_,(forget 1).continuous.comp (continuous_subtype_val.comp A.continuous)⟩,hA⟩

end Planar.PeriodicData
