module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForceBochner
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Products of smooth time functions and dense spatial directions

Approximate a vector-valued simple function one indicator at a time.
Its constant value can be approximated by a vector from any dense
family. The scalar indicator can then be approximated at an accuracy
depending on the norm of this fixed vector.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ForceDensity

open Set MeasureTheory Filter
open scoped ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

def ScalarDensity (T : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc 0 T)) →
    ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ d : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
        eLpNorm (d-f) 2 (volume.restrict (Icc 0 T)) ≤ ε

omit [NormedSpace ℝ X] in
private theorem indicator_value (j : Y → X) (hj : DenseRange j) (c : X)
    {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hμ : μ s < ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ y, eLpNorm (s.indicator (fun _ => j y) - s.indicator (fun _ => c)) 2 μ ≤ δ := by
  let A := μ s ^ (1 / (2:ℝ≥0∞).toReal)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hμ.ne
  obtain ⟨b,_,hb,hb'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.div_pos hδ.ne' hA)
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (hj c) b (ENNReal.ofReal_pos.mp hb)
  rw [dist_comm,dist_eq_norm] at hy
  refine ⟨y,?_⟩
  change eLpNorm (fun x => s.indicator (fun _ => j y) x - s.indicator (fun _ => c) x) 2 μ ≤ δ
  rw [← Set.indicator_sub]
  refine (eLpNorm_indicator_const_le _ _ hs.nullMeasurableSet).trans ?_
  have h : ‖j y - c‖ₑ ≤ δ / A := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hy.le).trans hb'.le
  rw [mul_comm]
  exact (mul_le_mul_right h A).trans ENNReal.mul_div_le

private theorem indicator_scalar (hd : ScalarDensity T) (x : X)
    {s : Set ℝ} (hs : MeasurableSet s) (hμ : (volume.restrict (Icc 0 T)) s < ∞)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ d : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) d ∧ tsupport d ⊆ Ioo 0 T ∧
      eLpNorm ((fun t => d t • x) - s.indicator (fun _ => x)) 2
        (volume.restrict (Icc 0 T)) ≤ δ := by
  let μ := volume.restrict (Icc (0:ℝ) T)
  let χ := s.indicator (fun _ => (1:ℝ))
  have hχ : MemLp χ 2 μ := memLp_indicator_const 2 hs _ (Or.inr hμ.ne)
  obtain ⟨d,hc,hS,he⟩ := hd χ hχ (ENNReal.div_pos hδ.ne' (ENNReal.ofReal_lt_top
    (r := ‖x‖)).ne).ne'
  refine ⟨d,hc,hS,?_⟩
  have hmeas := ((hc.continuous.smul (continuous_const (y := x))).aestronglyMeasurable
    (μ := μ)).sub (memLp_indicator_const 2 hs x (Or.inr hμ.ne)).aestronglyMeasurable
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := d - χ) (c := ‖x‖) hmeas ?_ 2).trans
    ((mul_le_mul_right he _).trans ENNReal.mul_div_le)
  apply Eventually.of_forall
  intro t
  have h : s.indicator (fun _ => x) t = χ t • x := by
    by_cases ht : t ∈ s <;> simp [χ,ht]
  change ‖d t • x - s.indicator (fun _ => x) t‖ ≤ ‖x‖ * ‖(d-χ) t‖
  rw [h,← sub_smul,norm_smul,Pi.sub_apply,mul_comm]

theorem tensor_density (hd : ScalarDensity T) (j : Y → X) (hj : DenseRange j)
    (P : (ℝ → X) → Prop)
    (hp : ∀ (d : ℝ → ℝ) (y : Y), ContDiff ℝ (⊤ : ℕ∞) d → tsupport d ⊆ Ioo 0 T →
      P (fun t => d t • j y))
    (ha : ∀ f g, P f → P g → P (f+g))
    {f : ℝ → X} (hf : MemLp f 2 (volume.restrict (Icc 0 T)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → X, eLpNorm (f-g) 2 (volume.restrict (Icc 0 T)) ≤ ε ∧ P g := by
  refine hf.induction_dense (by norm_num) P ?_ ha hε
  intro c s hs hμ η hη
  obtain ⟨δ,hδ,hhalf⟩ := exists_Lp_half X (volume.restrict (Icc 0 T)) 2 hη
  obtain ⟨y,hy⟩ := indicator_value j hj c hs hμ hδ
  obtain ⟨d,hc,hS,he⟩ := indicator_scalar hd (j y) hs hμ hδ
  refine ⟨_,?_,hp d y hc hS⟩
  have h := hhalf _ _ he hy
  rw [sub_add_sub_cancel] at h
  exact h.le

end ControlFoundations.ForceDensity
