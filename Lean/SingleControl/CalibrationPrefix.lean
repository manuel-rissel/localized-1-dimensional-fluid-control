module
public import SingleControl.CalibrationLimit
public import SingleControl.PulseCutQuadrature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Prefix sums of the incoming packet contribution -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.Pulse.ListData
open Planar.ArcControl SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {B M K A₀ θ h r R : ℝ} {ψ : ℝ → ℝ} {z : Scalar (interior A)} {w : Wall L}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c} {σ : ℝ}

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {h : ι → ℝ} {s : ∀ i, Fin (N i) → ℝ}
  {a b : ℝ} {β : ℝ → ℝ} {β' : ι → ℝ → ℝ}

theorem sampled_weights (ht : Tendsto h l (𝓝[>] 0))
    (hn : ∀ᶠ i in l, a + N i*h i = b)
    (hs : ∀ᶠ i in l, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β l (Icc a b)) (τ : ℝ) :
    Tendsto (fun i => ∑ j, if s i j ≤ τ then h i*β' i (s i j) else 0) l
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t)) := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |β t| ≤ C :=
    (hD _ ht).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 2 / (|b-a|+1)
  have hη : 0 < η := by unfold η; positivity
  have he : η*(|b-a|+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn
      (s := Icc a b))) _ (half_pos hη)
  have hv := Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hη)
  have h₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have ht' : Tendsto (fun n => C*h n) l (𝓝 0) := by simpa using h₀.const_mul C
  filter_upwards [hn,hs,ht.eventually self_mem_nhdsWithin,h₀.eventually (gt_mem_nhds hd),
    ht'.eventually (gt_mem_nhds (half_pos hε)),hv] with i hi hs' hp hi' hC' hh
  rw [Real.dist_eq]
  refine (cut_quadrature hp hi hc hη.le hC hb
    (a := fun j => h i*β' i (s i j)) ?_ hs' τ).trans_lt ?_
  · intro j t hmem
    have h₁ : s i j ∈ interval a (h i) j := Ioc_subset_Icc_self (hs' j)
    have hh' := interval_subset hp hi.le j
    have h₂ : |β (s i j) - β t| < η/2 := by
      rw [← Real.dist_eq]
      exact hf _ (hh' h₁) _ (hh' hmem) (by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [h₁.1,h₁.2,hmem.1,hmem.2])
    have h₃ := hh (s i j) (hh' h₁)
    rw [Real.dist_eq,abs_sub_comm] at h₃
    rw [mul_div_cancel_left₀ _ (show 0 < h i from hp).ne']
    exact (abs_sub_le _ (β (s i j)) _).trans
      ((add_le_add h₃.le h₂.le).trans_eq (add_halves η))
  have he' := mul_lt_mul_of_pos_left
    (lt_add_of_le_of_pos (le_abs_self (b-a)) zero_lt_one) hη
  linarith

theorem incoming_prefix (dom : Domain Ω Γ)
    (ht : Tendsto h l (𝓝[>] 0)) (hn : ∀ᶠ i in l, a + N i*h i = b)
    (hs : ∀ᶠ i in l, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hc : Continuous β) (hu : TendstoUniformlyOn β' β l (Icc a b))
    {z : ι → Scalar Ω} {v : Scalar Ω} {D : ℝ}
    (hz : Tendsto (fun i => normalized dom (z i) (h i) v) l (𝓝 D)) (τ : ℝ) :
    Tendsto (fun i => ∑ j, if s i j ≤ τ then
      ⟪recover dom (β' i (s i j) • z i),recover dom v⟫_ℝ else 0) l
      (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t * D)) := by
  rw [integral_mul_const]
  refine ((sampled_weights ht hn hs hc hu τ).mul hz).congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  change 0 < h i at hi
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul,real_inner_smul_left,normalized]
    field_simp
  rw [zero_mul]

/-- The subsequence is chosen before the parameter sequence, the time
coefficient and the vorticity test. It serves the entire compact family. -/
theorem incoming_limit (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (align : AlignedFrame f c σ) (hψ : SingleControl.Inlet.Trace c ψ)
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] ψ)
    (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) (hθ : 0 < θ)
    {N : ℕ → ℕ} {h : ℕ → ℝ} {s : ∀ i, Fin (N i) → ℝ} {z : ℕ → Scalar (interior A)}
    (ht : Tendsto h atTop (𝓝[>] 0)) (hn : ∀ᶠ i in atTop, a + N i*h i = b)
    (hs : ∀ᶠ i in atTop, ∀ j, s i j ∈ Ioc (a+h i*j.val) (a+h i*j.val+h i))
    (hd : ∀ᶠ i in atTop, ∃ w, Delivered f A E δ B M K A₀ θ r R (h i) (fullTrace f σ ψ) (z i) w) :
    ∃ (e : Wall L) (p : ℕ → ℕ), StrictMono p ∧
      ‖e‖ ≤ correctionConstant A₀ M B K r R * θ * √L ∧
      ∀ {β : ℝ → ℝ} {β' : ℕ → ℝ → ℝ}, Continuous β →
        TendstoUniformlyOn β' β atTop (Icc a b) → ∀ v τ,
      Tendsto (fun i => ∑ j, if s (p i) j ≤ τ then
        ⟪recover dom (β' i (s (p i) j) • z (p i)),recover dom v⟫_ℝ else 0) atTop
        (𝓝 (∫ t in Ioc a b ∩ Iic τ, β t *
          (functional dom y v + wallLoad tube dom e v))) := by
  obtain ⟨e,p,hp,he,hq⟩ := normalized_subsequence tube dom align hψ hy hB hr hR hA hθ ht hd
  refine ⟨e,p,hp,he,?_⟩
  intro β β' hc hu v τ
  exact incoming_prefix dom (s := fun i => s (p i)) (N := N ∘ p) (z := z ∘ p)
    (ht.comp hp.tendsto_atTop) (hp.tendsto_atTop.eventually hn)
    (hp.tendsto_atTop.eventually hs) hc hu (hq v) τ

end SingleControl.Calibration
