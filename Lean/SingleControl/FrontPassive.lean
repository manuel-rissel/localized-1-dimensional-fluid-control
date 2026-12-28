module
public import SingleControl.FrontBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform profile comparison for the injected part of a viscous passage -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m a d F : Plane → ℝ} {Y : Extension.Flow K m} {ε : ℝ}
local notation "μ" => volume.restrict Ω

theorem both_bounds (dom : Domain Ω Γ) (ha : Continuous a) (hd : ContDiff ℝ ∞ d)
    (hf : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ frontier Ω, |incoming F s x| ≤ M) ∧
      ∀ σ p : ℝ, ∀ x ∈ Ω, |front a d profile p σ x| ≤ M := by
  obtain ⟨B,hB,hp,hq⟩ := profile_bound
  obtain ⟨N,hn⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨L,hl⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn
    (factor_cont ha hd).continuousOn
  refine ⟨max (B * |N|) (|L| * B),le_max_of_le_left (by positivity),?_,?_⟩
  · intro s hs x hx
    rw [incoming,abs_mul]
    exact le_max_of_le_left (mul_le_mul (hq s hs)
      ((hn x (frontier_subset_closure hx)).trans (le_abs_self _)) (abs_nonneg _) hB.le)
  · intro σ p x hx
    change |factor a d x * profile _| ≤ _
    rw [abs_mul]
    exact le_max_of_le_right (mul_le_mul ((hl x (subset_closure hx)).trans (le_abs_self _))
      (hp _) (abs_nonneg _) (abs_nonneg _))

theorem Tests.passive (ht : Tests Ω Y a d F (ε/2))
    (dom : Domain Ω Γ) (ha : Continuous a) (hd : ContDiff ℝ ∞ d)
    (hi : ∀ x ∈ Ω, 0 < d x) (hw : ∀ x ∈ frontier Ω, d x = 0)
    (hf : Continuous F) (hε : 0 < ε) (R : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ (κ : ℝ) (D : Drift Ω)
      (z : ℝ → Scalar Ω) (W : ℝ → H Ω) (e : ℝ → ℝ),
      0 < κ → κ ≤ σ^4 → WallPath κ 1 D z W (incoming F) → z 0 = 0 →
      NearDrift D (base Y σ) e 1 1 →
      (∀ s ∈ Icc (0:ℝ) 1, accumulated e s ≤ R*σ^2) →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ᵐ x ∂μ, |z s x - front a d profile (P s) σ x| ≤ ε := by
  obtain ⟨M,hM,hm,hb⟩ := both_bounds dom ha hd hf
  obtain ⟨b,he⟩ := decay_small M (half_pos hε)
  obtain ⟨L,θ,hL,hθ,hw'⟩ := ht.sees dom ha hd hi hw hf (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,hw',margins hθ R L b] with σ hσ hs' hbud
  intro κ D z W e hκ hk hz h₀ hn hd' s hs
  have hp : 0 < σ := hσ
  obtain ⟨hr,hk',hc⟩ := hbud κ hκ hk
  have hi' : ∀ᵐ x ∂μ, |z 0 x| ≤ M := by
    rw [h₀]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]
    simpa using hM
  have hcmp := hz.compare dom hκ hM hi' hm hs
  rw [h₀] at hcmp
  filter_upwards [hcmp,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
  have hw' := Sees.window dom.isOpen (hs' s hs x hx') hn hs.2 zero_le_one
    (by positivity) ((one_mul _).le.trans ((hd' s hs).trans hr)) hk' hc hκ
  exact (hx _ _ b (hb σ (P s) x hx') (half_pos hε).le hw').trans (by linarith)

end SingleControl.Reversal
