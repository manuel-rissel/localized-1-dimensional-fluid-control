module

public import SingleControl.PulseTrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Time testing the normal packet moments

At each endpoint one tests the physical vorticity with the actual value
of the time multiplier there. The extra factor of the mesh in the radius
is retained until the final estimate.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.ListData
open Set Real Filter Topology MeasureTheory

variable {m : ℕ} (d : ListData m) {x y R : ℝ} {ρ : ℝ → ℝ}

theorem weighted_slot (j : Fin m) (D : ℝ) (P : ℝ → ℝ)
    (hp : Tendsto (fun r => P r / r) (𝓝[>] 0) (𝓝 (-D)))
    (hg : Continuous (d.rate j)) (hr : Continuous ρ)
    (hR : 0 ≤ R) (hb : ∀ t ∈ Icc x y, |ρ t| ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, x + n*h ≤ y →
    ∀ i : Fin n, ∀ t ∈ interval x h i,
      |(-ρ (ending x h (i,j)) * P (d.slots x h hh (i,j)).r) / h -
        ρ t * d.rate j t * D| < ε := by
  have hG := d.nonneg
  let Q := R*(d.G+1) + R*|D| + 1
  have hQ : 0 < Q := by unfold Q; positivity
  let η := ε / Q
  have hη : 0 < η := div_pos hε hQ
  have he : η*Q = ε := div_mul_cancel₀ _ hQ.ne'
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hp η hη
  have hc : Continuous (fun t => ρ t * d.rate j t * D) :=
    (hr.mul hg).mul continuous_const
  obtain ⟨a,ha,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn
      (s := Icc x y))) _ hη
  have ht : Tendsto (fun h : ℝ => h*(d.G+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const (d.G+1)
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [ht.eventually (gt_mem_nhds hδ),Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT ha,Ioo_mem_nhdsGT hη] with h hhδ h₁ hhₐ hhη
  intro hh n hn i t hmem
  let s := ending x h (i,j)
  let r := (d.slots x h hh (i,j)).r
  have hr₀ : 0 < r := (d.slots x h hh (i,j)).pos
  have hs : s ∈ interval x h i := end_mem x hh i j
  have hst := interval_subset hh hn i
  have hu := hb s (hst hs)
  have h₀ : |P r / r + D| < η := by
    simpa [Real.dist_eq] using hd hr₀ (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hr₀]
      exact (d.radius_bounds x hh h₁.2.le (i,j)).2.trans_lt hhδ)
  have h₁' : |ρ s * d.rate j s * D - ρ t * d.rate j t * D| < η := by
    simpa [Real.dist_eq] using hf _ (hst hs) _ (hst hmem) (by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hs.1,hs.2,hmem.1,hmem.2,hhₐ.2])
  have h₂ : |-ρ s * (r/h) * (P r/r + D)| ≤ R*(d.G+1)*η := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (div_pos hr₀ hh)]
    have hk : r/h ≤ d.G+1 := (div_le_iff₀ hh).mpr (by
      rw [mul_comm]; exact (d.radius_bounds x hh h₁.2.le (i,j)).2)
    exact mul_le_mul (mul_le_mul hu hk (div_pos hr₀ hh).le hR)
      h₀.le (abs_nonneg _) (by positivity)
  have h₃ : |ρ s * D * h| ≤ R*|D| * η := by
    rw [abs_mul,abs_mul,abs_of_pos hh]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      hhη.2.le hh.le (by positivity)
  change |(-ρ s * P r) / h - ρ t * d.rate j t * D| < ε
  have hratio : r/h = d.rate j s + h := mul_div_cancel_left₀ _ hh.ne'
  rw [show (-ρ s * P r) / h - ρ t * d.rate j t * D =
      (-ρ s * (r/h) * (P r/r + D) + ρ s * D * h) +
        (ρ s * d.rate j s * D - ρ t * d.rate j t * D) by
    have heq : -ρ s * (r/h) * (P r/r) = (-ρ s * P r) / h := by
      field_simp
    rw [mul_add (-ρ s * (r/h)),heq,hratio]
    ring]
  refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₂ h₃)) le_rfl) ?_)
  unfold Q at he
  linarith

end SingleControl.Pulse.ListData
