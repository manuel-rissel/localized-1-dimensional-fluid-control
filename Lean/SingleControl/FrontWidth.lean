module
public import SingleControl.FrontGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A front is confined to an inlet strip of width proportional to the passage -/
@[expose] public section
namespace SingleControl.Reversal
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ U A : Set Plane} {a d : Plane → ℝ} {Y : Plane → Plane}

theorem back_ray (hd : ContDiff ℝ ∞ d) {x v : Plane} {σ : ℝ} (hσ : 0 < σ)
    (hx : d x ≤ σ) (h : ∀ r ∈ Icc (-2:ℝ) 0, 1/2 < fderiv ℝ d (x + (r*σ) • v) v) :
    d (x + ((-2:ℝ)*σ) • v) < 0 := by
  let f := fun r : ℝ => d (x + (r*σ) • v)
  let g := fun r : ℝ => σ * fderiv ℝ d (x + (r*σ) • v) v
  have hg (r : ℝ) : HasDerivAt f (g r) r := by
    have he : HasDerivAt (fun r : ℝ => x + (r*σ) • v) (σ • v) r := by
      simpa using ((((hasDerivAt_id' r).mul_const σ).smul_const v).const_add x)
    simpa [g,f,Function.comp_def] using
      ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r he)
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g (by norm_num : (-2:ℝ) < 0)
    (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => hg r)
  have he' : σ*(1/2) < g r := mul_lt_mul_of_pos_left (h _ (Ioo_subset_Icc_self hr)) hσ
  rw [he] at he'
  simp only [f,zero_mul,zero_smul,add_zero] at he'
  linarith

theorem confinement (dom : Domain Ω Γ) (hd : ContDiff ℝ ∞ d) (hi : ∀ x ∈ Ω, 0 < d x)
    (hy : Continuous Y) (hw : ∀ x ∈ frontier Ω ∩ tsupport a, fderiv ℝ d x (Y x) = 1)
    (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A) (ha : closure Ω ∩ tsupport a ⊆ U)
    {k : ℝ} (hk : ∀ x ∈ Ω, 2 * ‖Y x‖ ≤ k) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, Confined Ω A a d σ (k*σ) := by
  have hc := dom.bounded.isCompact_closure.inter_right (isClosed_tsupport a)
  obtain ⟨r,hr,hu'⟩ := hc.exists_cthickening_subset_open ho ha
  have ht : Tendsto (fun σ : ℝ => k * σ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_mul k
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hr),transverse dom hd hi hy hw]
    with σ hσ hkr hs
  have h₀ : 0 < σ := hσ
  intro x hx hdist
  by_contra! hh
  have hback := back_ray hd h₀ hh.2 (hs x ⟨hx,hh.1⟩ hh.2)
  have hnear : wallDist Ω x ≤ k*σ := by
    by_contra! h
    apply hback.not_ge
    apply le_of_lt
    apply hi
    apply dom.wall_ball hx
    apply lt_of_le_of_lt _ h
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos h₀]
    exact (show 2 * σ * ‖Y x‖ = 2 * ‖Y x‖ * σ by ring).trans_le
      (mul_le_mul_of_nonneg_right (hk x hx) h₀.le)
  obtain ⟨y,hy',he⟩ := isClosed_frontier.exists_infDist_eq_dist dom.wall_ne x
  have hxy : dist x y ≤ k*σ := he.symm.le.trans hnear
  have hyu := hu' (mem_cthickening_of_dist_le _ _ _ _
    ⟨subset_closure hx,hh.1⟩ ((dist_comm y x).le.trans (hxy.trans (le_of_lt hkr))))
  exact hdist.not_ge ((infDist_le_dist_of_mem (hu ⟨hy',hyu⟩)).trans hxy)

end SingleControl.Reversal
