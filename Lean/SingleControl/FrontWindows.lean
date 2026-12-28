module
public import SingleControl.FrontArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Comparison windows that read the normal profile -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m a d F : Plane → ℝ} {Y : Extension.Flow K m}
    {ε σ θ : ℝ}

def incoming (F : Plane → ℝ) (t : ℝ) (x : Plane) := ψ t * F x

theorem in_tube {x y : Plane} {s t : ℝ} (hσ : 0 < σ)
    (h : ‖vector y - vector (arc Y x s t σ)‖ < θ * σ) :
    ∃ v : Plane, ‖v‖ < θ ∧ nearby Y x s t σ v = y := by
  let z := arc Y x s t σ
  refine ⟨σ⁻¹ • (y-z),?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),inv_mul_lt_iff₀ hσ,
      mul_comm σ,← dist_eq_norm]
    exact lt_of_le_of_lt (spatial_distance _ _) h
  rw [nearby,smul_inv_smul₀ hσ.ne']
  exact add_sub_cancel _ _

theorem Tests.sees (ht : Tests Ω Y a d F ε)
    (dom : Domain Ω Γ) (ha : Continuous a) (hd : ContDiff ℝ ∞ d)
    (hi : ∀ x ∈ Ω, 0 < d x) (hw : ∀ x ∈ frontier Ω, d x = 0)
    (hf : Continuous F) (hε : 0 < ε) :
    ∃ L θ : ℝ, 0 ≤ L ∧ 0 < θ ∧ ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ Ω,
        Sees Ω (base Y σ) s 0 (incoming F) x
          (front a d profile (P s) σ x) ε L (θ*σ) := by
  obtain ⟨L,hL,hl⟩ := arc_uniform Y dom
  obtain ⟨r,hr,h₁⟩ := ht.wall_radius dom ha hd hw hf
  obtain ⟨q,hq,h₂⟩ := ht.initial_radius dom ha hd hi hε
  refine ⟨L,min q r,hL,lt_min hq hr,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hq,Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT zero_lt_one]
    with σ hq' hr' hσ
  intro s hs x hx
  refine ⟨0,_,hl σ (Ioo_subset_Icc_self hσ) s hs x hx,Or.inl ⟨rfl,?_⟩,?_⟩
  · filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,Lp.coeFn_zero ℝ 2
      (volume.restrict Ω)] with y hy hz
    intro hy'
    obtain ⟨v,hv,rfl⟩ := in_tube hσ.1 hy'
    rw [hz]
    simpa using (h₂ σ hq' v (lt_min_iff.mp hv).1 x hx s hs hy).le
  · rw [sub_zero]
    intro t ht' y hy hy'
    obtain ⟨v,hv,rfl⟩ := in_tube hσ.1 hy'
    rw [zero_add]
    exact (h₁ σ hr' v (lt_min_iff.mp hv).2 x hx s hs t ⟨ht'.1,ht'.2.trans hs.2⟩ hy).le

end SingleControl.Reversal
