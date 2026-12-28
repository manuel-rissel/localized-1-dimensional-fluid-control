module

public import SingleControl.PulseFamily
public import SingleControl.PulseCutLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Packet moment sums for moving program parameters

The shapes and amplitude list stay fixed. Only the sampled rate functions
vary, with uniform convergence on the active interval.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Program
open Set Real Filter Topology MeasureTheory ListData

variable {m : ℕ} {K : Type} [TopologicalSpace K] (A : Program K m)
  {x y : ℝ} {κ : Type*} {l : Filter κ} {N : κ → ℕ} {h : κ → ℝ}
  {k : κ → K} {v : K}

theorem slot_limit (j : Fin m) (D : ℝ) (P : ℝ → ℝ)
    (hp : Tendsto (fun r => P r / r) (𝓝[>] 0) (𝓝 (-D)))
    (hg : Continuous (A.g v j))
    (hk : TendstoUniformlyOn (fun n => A.g (k n) j) (A.g v j) l (Icc x y))
    (h₀ : ∀ n, 0 < h n) (hn : ∀ n, x + N n * h n = y) (ht : Tendsto h l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ i : Fin (N n), ∀ t ∈ interval x (h n) i,
      |(-P ((A.data (k n)).slots x (h n) (h₀ n) (i,j)).r) / h n -
        A.g v j t * D| < ε := by
  have hG := A.base.nonneg
  let Q := A.base.G+1+2*|D|+1
  have hQ : 0 < Q := by unfold Q; positivity
  let η := ε / Q
  have hη : 0 < η := div_pos hε hQ
  have he : η*Q = ε := div_mul_cancel₀ _ hQ.ne'
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hp η hη
  have hc : Continuous (fun t => A.g v j t * D) := hg.mul continuous_const
  obtain ⟨a,ha,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn
      (s := Icc x y))) _ hη
  have ht' : Tendsto (fun n => h n*(A.base.G+1)) l (𝓝 0) :=
    by simpa using ht.mul_const (A.base.G+1)
  have he' := Metric.tendstoUniformlyOn_iff.mp hk η hη
  filter_upwards [ht'.eventually (gt_mem_nhds hδ),ht.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds ha),ht.eventually (gt_mem_nhds hη),he']
    with n hhδ h₁ hhₐ hhη hv
  intro i t hmem
  let s := ending x (h n) (i,j)
  let r := ((A.data (k n)).slots x (h n) (h₀ n) (i,j)).r
  have hh := h₀ n
  have hr : 0 < r := ((A.data (k n)).slots x (h n) hh (i,j)).pos
  have hs : s ∈ interval x (h n) i := end_mem x hh i j
  have hst := interval_subset hh (hn n).le i
  have hr' : r ≤ h n*(A.base.G+1) := ((A.data (k n)).radius_bounds x hh h₁.le (i,j)).2
  have h₁' : |P r / r + D| < η := by
    simpa [Real.dist_eq] using hd hr (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hr]
      exact hr'.trans_lt hhδ)
  have h₂ : |A.g v j s * D - A.g v j t * D| < η := by
    simpa [Real.dist_eq] using hf _ (hst hs) _ (hst hmem) (by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hs.1,hs.2,hmem.1,hmem.2,hhₐ])
  have h₃ : |-(r/h n) * (P r/r + D)| ≤ (A.base.G+1)*η := by
    rw [abs_mul,abs_neg,abs_of_pos (div_pos hr hh)]
    have h : r / h n ≤ A.base.G+1 := (div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hr')
    exact mul_le_mul h h₁'.le (abs_nonneg _) (by positivity)
  have h₄ : |D * h n| ≤ |D| * η := by
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hhη.le (abs_nonneg _)
  have h₅ : |D * (A.g (k n) j s - A.g v j s)| ≤ |D| * η := by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hv s (hst hs)).le)
      (abs_nonneg _)
  have hratio : r/h n = A.g (k n) j s + h n := mul_div_cancel_left₀ _ hh.ne'
  change |(-P r) / h n - A.g v j t * D| < ε
  rw [show (-P r) / h n - A.g v j t * D =
      (-(r/h n) * (P r/r + D) + D * h n) +
        D * (A.g (k n) j s - A.g v j s) + (A.g v j s * D - A.g v j t * D) by
    have heq : -(r/h n) * (P r/r) = (-P r) / h n := by field_simp
    rw [mul_add (-(r/h n)),heq,hratio]
    ring]
  refine (abs_add_le _ _).trans_lt ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₃ h₄)) h₅)) le_rfl).trans_lt ?_)
  unfold Q at he
  linarith

end SingleControl.Pulse.Program
