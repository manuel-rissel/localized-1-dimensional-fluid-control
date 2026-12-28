module
public import SingleControl.FrontPassive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The first normal moment of a viscous passive solution -/
@[expose] public section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ A U : Set Plane} {m ρ g F : Plane → ℝ} (Y : Extension.Flow K m)
local notation "μ" => volume.restrict Ω

theorem speed_smooth (h : Injection.Depth Ω ρ) : ContDiff ℝ ∞ (speed ρ Y.Z) :=
  ((h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply Y.smooth).neg

theorem Tests.replace {Y : Extension.Flow K m} {a a' d : Plane → ℝ} {ε : ℝ}
    (h : Tests Ω Y a d F ε) (he : EqOn a' a (frontier Ω)) : Tests Ω Y a' d F ε := by
  constructor
  · intro x hx s hs t ht
    simpa only [factor,he hx] using h.boundary x hx s hs t ht
  · intro x hx s hs z hz hr
    simpa only [factor,he hx] using h.initial x hx s hs z hz hr

theorem local_weight (ho : IsOpen U) (ha : closure (frontier Ω ∩ Function.support F) ⊆ U)
    {u : Plane → ℝ} (hs : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ F) :
    ∃ a : Plane → ℝ, ContDiff ℝ ∞ a ∧ tsupport a ⊆ U ∧
      EqOn a (weight u F) (frontier Ω) := by
  obtain ⟨V,hV,h₁,h₂⟩ := normal_exists_closure_subset isClosed_closure ho ha
  obtain ⟨χ,hχ,_,ht,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hV isClosed_closure h₁
  refine ⟨fun x => χ x * weight u F x,hχ.mul (hf.mul (hs.pow 2)),
    tsupport_mul_subset_left.trans ?_,?_⟩
  · rwa [tsupport,ht]
  intro x hx
  by_cases h : F x = 0
  · simp [weight,h]
  simp only [(he x).mp (subset_closure ⟨hx,h⟩),one_mul]

theorem harmonic_limit (dom : Domain Ω Γ) (hA : A ⊆ frontier Ω) (hne : A.Nonempty)
    (ho : IsOpen U) (hu : frontier Ω ∩ U ⊆ A) (ha : closure (frontier Ω ∩ Function.support F) ⊆ U)
    (hρ : Injection.Depth Ω ρ) (hf : ContDiff ℝ ∞ F)
    (hon : ∀ x ∈ frontier Ω, F x ≠ 0 → 0 < speed ρ Y.Z x)
    (hg : ContDiff ℝ ∞ g) (hl : ∀ x ∈ Ω, planarLap g x = 0)
    (hw : EqOn g (weight (speed ρ Y.Z) F) (frontier Ω))
    {δ : ℝ} (hδ : 0 < δ) (k₀ : ℝ) :
    ∃ k ≥ k₀, 0 < k ∧ ∀ R : ℝ, ∀ ε > 0, ∀ᶠ σ : ℝ in 𝓝[>] 0,
    ∀ (κ : ℝ) (D : Drift Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω) (e : ℝ → ℝ),
      0 < κ → κ ≤ σ^4 → WallPath κ 1 D z W (incoming F) → z 0 = 0 →
      NearDrift D (base Y σ) e 1 1 →
      (∀ s ∈ Icc (0:ℝ) 1, accumulated e s ≤ R*σ^2) →
      ∀ s ∈ Icc (0:ℝ) 1, (∀ᵐ x ∂μ, k*σ < infDist x A → |z s x| ≤ σ^3) →
      ∀ᵐ x ∂μ, δ ≤ infDist x A →
        dist (curlVelocity dom (z s) x) ((-(σ^2 * moment s)) • turn (gradient g x)) ≤ σ^2*ε := by
  let u := speed ρ Y.Z
  have hs : ContDiff ℝ ∞ u := speed_smooth Y hρ
  obtain ⟨a,hsm,hsub,hae⟩ := local_weight ho ha hs hf
  obtain ⟨k',hk',hstrip⟩ := regular_strip (a := a) dom hρ ho hu
    (fun x hx => hsub hx.2) hs.continuous
  let k := max k₀ k'
  have hk : 0 < k := hk'.trans_le (le_max_right _ _)
  refine ⟨k,le_max_left _ _,hk,?_⟩
  intro R ε hε
  obtain ⟨C,hC,hc⟩ := front_identification dom hA hne hδ
  let B := ε / (2 * (C*k^2 + 1))
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨η,hη,hte⟩ := tests (Ω := Ω) (F := F) Y (half_pos hB)
  obtain ⟨b,hb⟩ := regularize hs hf.continuous hon hη
  have ht := (hte hρ hon hb).replace hae
  have hd := hb.smooth hρ
  have hi := hb.positive hρ
  have hz := delay_zero hρ b
  have hp := ht.passive dom hsm.continuous hd hi hz hf.continuous hB R
  have hv := hc a _ g hsm hd hg (fun x hx => (hi x hx).le) hz (hw.trans hae.symm) hl k hk _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,hstrip,hp,hv] with σ hσ hq hp' hv'
  intro κ D z W e hκ hk' hw' h₀ hn he s hs' ht'
  have h₀' : 0 < σ := hσ
  have hconf : Confined Ω A a (delay ρ b) σ (k*σ) := by
    intro x hx hx'
    exact hq F b η hb _ hx ((mul_le_mul_of_nonneg_right (le_max_right _ _) h₀'.le).trans_lt hx')
  have h := hv' hconf s hs' B hB.le _ (hp' κ D z W e hκ hk' hw' h₀ hn he s hs') ht'
  have he' : 2 * (C*k^2 + 1) * B = ε := by unfold B; field_simp
  filter_upwards [h] with x hx
  exact fun hd' => (hx hd').trans (mul_le_mul_of_nonneg_left
    (by linarith only [he',hB]) (sq_nonneg σ))

end SingleControl.Reversal
