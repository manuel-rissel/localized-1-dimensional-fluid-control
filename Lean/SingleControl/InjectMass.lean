module
public import SingleControl.InjectProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A uniform positive lower bound for the heat packet mass -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {f u χ : Plane → ℝ} {V : Plane → Vec} {Dg : H Ω} {a : ℝ → ℝ} {σ L C : ℝ}


def UnitHeat (Ω : Set Plane) (ψ : Plane → ℝ) (M r : ℝ) (q : Scalar Ω) : Prop :=
  ∃ (u : Plane → ℝ) (a : ℝ → ℝ) (P : ℝ → Scalar Ω) (G : ℝ → H Ω),
    EqOn u ψ (frontier Ω) ∧ (∫ t in (0:ℝ)..(r^2), a t) = r ∧
    WallPath 1 (r^2) 0 P G (fun t x => a t*u x) ∧ P 0 = 0 ∧
    (∀ t ∈ Icc 0 (r^2), ‖P t‖^2 ≤ M/r) ∧ work (r^2) G ≤ M/r ∧
    (∀ᵐ x ∂volume.restrict Ω, 0 ≤ q x) ∧ P (r^2) = q

theorem shrink (hK : 0 < K) : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun r : ℝ => K*r) (𝓝 0) (𝓝 (K*0)) :=
    (continuous_const.mul continuous_id : Continuous (fun r : ℝ => K*r)).tendsto _
  rw [mul_zero] at h
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hK hr

theorem choose_large (hc : 0 ≤ C) (he : 0 < ε) : ∃ K > 0, C/K ≤ ε := by
  refine ⟨1+C/ε,by positivity,(div_le_iff₀ (by positivity : 0 < 1+C/ε)).mpr ?_⟩
  rw [mul_add,mul_one,mul_div_cancel₀ _ he.ne']
  exact le_add_of_nonneg_left he.le

theorem cutoff_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hk : ∀ t, 1 < |t| → φ t = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ t, |φ t| ≤ D := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 1)
    hφ.continuous.continuousOn
  refine ⟨1+|D|,by positivity,?_⟩
  intro t
  rcases le_or_gt |t| 1 with h|h
  · rw [← Real.norm_eq_abs (φ t)]
    exact (hD t (abs_le.mp h)).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  · rw [hk t h,abs_zero]
    positivity

theorem pairing_mass (dom : Domain Ω Γ) (hq : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ x y)
    (hy : ∀ᵐ z ∂volume.restrict Ω, |y z| ≤ K) :
    |⟪y,x⟫_ℝ| ≤ K*(∫ z in Ω, x z) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  rw [L2.inner_def,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp x).integrable (by norm_num)).const_mul _)
  filter_upwards [hq,hy] with z hx hy
  rw [Real.inner_apply,norm_mul,Real.norm_of_nonneg hx,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hy hx

theorem lower_algebra {m D T U : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hD : 0 < D) (h : (T+r*m)^2 ≤ (|m|/2)^2*r^2) (hu : |T| ≤ K*r*D*U) :
    (|m|/2)/(K*D) ≤ U := by
  have h₁ : |T+r*m| ≤ |m|/2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    exact h
  have h₂ := abs_sub_le (T+r*m) 0 T
  rw [sub_zero,add_sub_cancel_left,abs_mul,abs_of_pos hr,zero_sub,abs_neg] at h₂
  rw [div_le_iff₀ (by positivity : 0 < K*D)]
  exact le_of_mul_le_mul_left (by nlinarith only [h₁,h₂,hu]) hr

end SingleControl.Injection
