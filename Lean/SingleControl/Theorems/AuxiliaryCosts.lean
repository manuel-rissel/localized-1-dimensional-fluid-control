module

public import SingleControl.Theorems.AuxiliaryGradient

/-! # Explicit mesh-size bounds for the two energy costs -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.SmoothReturn
open scoped Topology ContDiff

def residualRate (C V W M δ : ℝ) : ℝ := C * (2 * (V + W + δ*M) * (δ*M))

def gradientRate (M δ : ℝ) : ℝ := distortion * (δ*M)

theorem limits (C V W M a b : ℝ) :
    Tendsto (fun δ => residualRate C V W M δ * (b-a)) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun δ => gradientRate M δ * (b-a)) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun δ => residualRate C V W M δ * (b-a)) := by
    unfold residualRate
    fun_prop
  have k : Continuous (fun δ => gradientRate M δ * (b-a)) := by
    unfold gradientRate
    fun_prop
  exact ⟨by simpa [residualRate] using h.tendsto 0,
    by simpa [gradientRate] using k.tendsto 0⟩

theorem fine_enough (C V W M a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ residualRate C V W M δ * (b-a) < ε ∧
      gradientRate M δ * (b-a) < ε := by
  obtain ⟨h,k⟩ := limits C V W M a b
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      residualRate C V W M δ * (b-a) < ε ∧ gradientRate M δ * (b-a) < ε :=
    ((h.eventually (gt_mem_nhds hε)).and (k.eventually (gt_mem_nhds hε))).filter_mono
      nhdsWithin_le_nhds
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and he).exists

variable {u D : ℝ → Plane → Plane} {s t M W V C ν δ : ℝ} {K : Set Plane}

theorem cell_bound (hd : Smooth D) (hν : |ν| ≤ V) (hM : 0 ≤ M)
    (hw : ∀ x ∈ K, ∀ r ∈ Icc s t, Through 1 (u r) x W)
    (hb : ∀ x ∈ K, ∀ r ∈ Icc s t, Through 2 (D r) x M)
    (hδ : t-s ≤ δ) (r : ℝ) (hr : r ∈ Icc s t) (x : Plane) (hx : x ∈ K) :
    ‖changeField ν (u r) (primitive D s r) x‖ ≤ 2 * (V + W + δ*M) * (δ*M) :=
  change_bound (primitive_smooth hd hr.1) hν (hw x hx r hr)
    (primitive_through hd hM (hb x hx) le_rfl hr.1 hr.2 (by linarith [hr.2]))

theorem cell_integral {E : Type} [NormedAddCommGroup E] {R : ℝ → E}
    (hR : Continuous R) (hst : s ≤ t) (h : ∀ r ∈ Icc s t, ‖R r‖ ≤ C) :
    (∫ r in s..t, ‖R r‖) ≤ C * (t-s) := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) hst (hR.norm.intervalIntegrable s t)
    (continuous_const.intervalIntegrable s t) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hh

/-- Integrated costs from all the pieces of a partition. -/
inductive Costs (A B : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
  | cell {s t r g : ℝ} (hr : r ≤ A*(t-s)) (hg : |g| ≤ B*(t-s)) : Costs A B s t r g
  | append {s t m r r' g g' : ℝ} :
      Costs A B s m r g → Costs A B m t r' g' → Costs A B s t (r+r') (g+g')

theorem Costs.bound {A B s t r g : ℝ} (h : Costs A B s t r g) :
    r ≤ A * (t-s) ∧ |g| ≤ B * (t-s) := by
  induction h with
  | cell hr hg => exact ⟨hr,hg⟩
  | append _ _ h k =>
    exact ⟨(add_le_add h.1 k.1).trans_eq (by ring),
      (abs_add_le _ _).trans ((add_le_add h.2 k.2).trans_eq (by ring))⟩

theorem cost_limit (C V W M a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r g, Costs (residualRate C V W M δ) (gradientRate M δ) a b r g →
      r < ε ∧ |g| < ε := by
  obtain ⟨δ,hδ,hr,hg⟩ := fine_enough C V W M a b hε
  exact ⟨δ,hδ,fun _ _ h => ⟨h.bound.1.trans_lt hr,h.bound.2.trans_lt hg⟩⟩

end SingleControl.Theorems.Auxiliary
