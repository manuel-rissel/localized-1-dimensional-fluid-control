module

public import SingleControl.PulseMesh
public import SingleControl.PulsePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the slot estimate to the cell moment

The scaled packet sum has a uniform error o(h), where h denotes the
length of a cell. The effective step functions converge uniformly to
the desired linear combination, including when the directions lie in L².
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.ListData
open Set MeasureTheory Filter Topology

variable {m n : ℕ} (d : ListData m) {x y h : ℝ}

/-- The mesh cell indexed by i, including the ends. -/
def interval (x h : ℝ) (i : Fin n) := Icc (x+h*i.val) (x+h*i.val+h)

theorem end_mem (x : ℝ) (hh : 0 < h) (i : Fin n) (j : Fin m) :
    ending x h (i,j) ∈ interval x h i := by
  have hm : 0 < (m:ℝ)+1 := by positivity
  have h₁ : ((j.val:ℝ)+1)/(m+1) ≤ 1 := div_le_one_of_le₀
    (add_le_add_left (Nat.cast_le.mpr j.isLt.le) _) hm.le
  have h₂ : 0 ≤ ((j.val:ℝ)+1)/(m+1) := by positivity
  rw [phase_eq]
  simp only [interval,mem_Icc]
  constructor <;> linarith [mul_nonneg hh.le h₂,mul_le_of_le_one_right hh.le h₁]

theorem interval_subset (hh : 0 < h) (hend : x + n * h ≤ y) (i : Fin n) :
    interval x h i ⊆ Icc x y := by
  have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  exact Icc_subset_Icc (le_add_of_nonneg_right (by positivity))
    (by linarith [mul_le_mul_of_nonneg_left hi hh.le])

/-- Sampled rates, with the positive floor appearing in every slot. -/
def averaged {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Fin m → E) (x h : ℝ) (i : Fin n) : E :=
  ∑ j, (d.rate j (ending x h (i,j)) + h) • D j

theorem averaged_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Fin m → E) (x : ℝ) (hh : 0 < h) (i : Fin n) :
    d.averaged D x h i = ∑ j, ((d.slots x h hh (i,j)).r / h) • D j := by
  unfold averaged
  apply Finset.sum_congr rfl
  intro j _
  simp only [slots,mul_div_cancel_left₀ _ hh.ne']

theorem averaged_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Fin m → E) (hc : ∀ j, ContinuousOn (d.rate j) (Icc x y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, x + n*h ≤ y → ∀ i : Fin n, ∀ t ∈ interval x h i,
      ‖d.averaged D x h i - ∑ j, d.rate j t • D j‖ < ε := by
  let M := ∑ j, ‖D j‖
  let η := ε / (M+1)
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp : 0 < M+1 := by positivity
  have hη : 0 < η := div_pos hε hp
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin m, ∀ t ∈ Icc x y, ∀ u ∈ Icc x y,
      |u-t| ≤ h → |d.rate j u-d.rate j t| < η/2 := by
    rw [eventually_all]
    intro j
    obtain ⟨δ,hδ,hj⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc j)) _ (half_pos hη)
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    intro t ht u hu hut
    simpa [Real.dist_eq] using hj _ hu _ ht ((Real.dist_eq u t).trans_lt (hut.trans_lt hh.2))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hη),hall] with h hh h₀
  intro n hn i t ht
  have hb := interval_subset hh.1 hn i
  rw [averaged,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  apply lt_of_le_of_lt (b := ∑ j, η * ‖D j‖)
  · apply Finset.sum_le_sum
    intro j _
    have hj := end_mem x hh.1 i j
    have ha := h₀ j _ (hb ht) _ (hb hj)
      (abs_sub_le_iff.mpr (by constructor <;> linarith [ht.1,ht.2,hj.1,hj.2]))
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_lt] at ha
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  · rw [← Finset.mul_sum]
    have he : η * (M+1) = ε := div_mul_cancel₀ _ hp.ne'
    change η * M < ε
    linarith

/-- The ordinary pulses have exactly zero integrated drift in every cell. -/
theorem cell_drift (x : ℝ) (hh : 0 < h) (hf : d.Fine h) (i : Fin n) :
    (∑ j, ∫ s in x+h*i.val..x+h*i.val+h, (d.slots x h hh (i,j)).signal s) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  let p := d.slots x h hh (i,j)
  have hd : 0 < spacing m h := by unfold spacing; positivity
  have hlow : x + h*i.val + spacing m h ≤ p.stop := by
    change x + h*i.val + spacing m h ≤ ending x h (i,j)
    rw [phase_eq]
    simp only [spacing]
    have h₀ : 0 < (m:ℝ)+1 := by positivity
    field_simp
    nlinarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) j.val)]
  have hend : p.stop ≤ x+h*i.val+h := (end_mem x hh i j).2
  have hstart : x + h*i.val ≤ p.stop-p.r^2 := by
    have hr : p.r^2 ≤ spacing m h / 2 := d.duration x hh hf (i,j)
    linarith
  have ha : p.phase (x+h*i.val) ∉ Ioo (0:ℝ) 1 :=
    fun ha => (not_lt_of_ge hstart) ((p.phase_mem _).mp ha).1
  have hb : p.phase (x+h*i.val+h) ∉ Ioo (0:ℝ) 1 :=
    fun hb => (not_lt_of_ge hend) ((p.phase_mem _).mp hb).2
  have ha' := p.valid.primitive_zero ha
  have hb' := p.valid.primitive_zero hb
  have h₁ := p.valid.smooth.continuous
  unfold primitive at ha' hb'
  have he := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (h₁.intervalIntegrable 0 (p.phase (x+h*i.val)))
    (h₁.intervalIntegrable _ (p.phase (x+h*i.val+h)))
  rw [ha',hb',zero_add] at he
  change (∫ s in x+h*i.val..x+h*i.val+h, p.signal s) = 0
  rw [p.integral,he,mul_zero]

/-- Combine normal moments with an error uniform in the location
and number of cells. D j is the pairing of the jth trace direction
with the outward derivative of the Dirichlet test. -/
theorem cell_pairing (D : Fin m → ℝ) (P : Fin m → ℝ → ℝ)
    (hp : ∀ j, Tendsto (fun ρ => P j ρ / ρ) (𝓝[>] 0) (𝓝 (-D j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, ∀ i : Fin n, ∀ x : ℝ,
      |(∑ j, P j (d.slots x h hh (i,j)).r) + h * d.averaged D x h i| < ε * h := by
  have hG := d.nonneg
  let η := ε / ((d.G+1) * (m+1))
  have hden : 0 < (d.G+1) * (m+1) := by positivity
  have hpη : 0 < η := div_pos hε hden
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j : Fin m, ∀ ρ ∈ Ioc (0:ℝ) (h*(d.G+1)),
      |P j ρ / ρ + D j| < η := by
    rw [eventually_all]
    intro j
    obtain ⟨δ,hδ,hj⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hp j) η hpη
    have ht : Tendsto (fun h : ℝ => h*(d.G+1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const (d.G+1)
        |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with h hh
    intro ρ hρ
    simpa [Real.dist_eq] using hj hρ.1 (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hρ.1]
      exact hρ.2.trans_lt hh)
  filter_upwards [hall,Ioo_mem_nhdsGT zero_lt_one] with h hj h₀
  intro hh n i x
  rw [d.averaged_eq D x hh i,Finset.mul_sum,← Finset.sum_add_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  apply lt_of_le_of_lt (b := ∑ _ : Fin m, η*(h*(d.G+1)))
  · apply Finset.sum_le_sum
    intro j _
    let ρ := (d.slots x h hh (i,j)).r
    have hr : 0 < ρ := (d.slots x h hh (i,j)).pos
    have hr' : ρ ≤ h*(d.G+1) := (d.radius_bounds x hh h₀.2.le (i,j)).2
    have ha := hj j ρ ⟨hr,hr'⟩
    change |P j ρ + h * ((ρ / h) • D j)| ≤ _
    rw [smul_eq_mul,show P j ρ + h*(ρ/h*D j) = (P j ρ / ρ + D j)*ρ by field_simp]
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul ha.le hr' hr.le hpη.le
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : η * ((d.G+1)*(m+1)) = ε := div_mul_cancel₀ _ hden.ne'
    rw [← he]
    nlinarith [mul_pos hpη (mul_pos hh (by positivity : 0 < d.G+1))]

end SingleControl.Pulse.ListData
