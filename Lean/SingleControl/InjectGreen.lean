module
public import SingleControl.InjectPositive
public import Boundary.ClassicalPoisson
public import Boundary.RestrictWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Wall flux of a smooth Dirichlet test -/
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


theorem continuous_mem (dom : Domain Ω Γ) {Y : Type*} [NormedAddCommGroup Y]
    {u : Plane → Y} (h : Continuous u) : MemLp u 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨C,hC⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable C
    (ae_restrict_of_forall_mem dom.isOpen.measurableSet (fun x hx => hC x (subset_closure hx)))

theorem smooth_graph (dom : Domain Ω Γ) (hu : ContDiff ℝ ∞ u)
    (h₀ : ∀ x ∈ frontier Ω, u x = 0)
    (hz : ⇑x =ᵐ[volume.restrict Ω] u) (hg : ⇑Dg =ᵐ[volume.restrict Ω] gradient u) :
    DirichletGraph x Dg := by
  have ht : LiftGraph x Dg u := by
    refine ⟨hu,0,0,⟨fun _ => 0,tendsto_const_nhds,by simp⟩,?_,?_⟩
    · filter_upwards [hz,Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with y hy he
      rw [hy,he,Pi.zero_apply,zero_add]
    · filter_upwards [hg,Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with y hy he
      rw [hy,he,Pi.zero_apply,zero_add]
  obtain ⟨A,hA,_⟩ := ht.positive_test dom (fun y hy => (h₀ y hy).le) (drift_zero _)
    (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨B,hB,_⟩ := (ht.smul (-1)).positive_test dom
    (fun y hy => by rw [h₀ _ hy,mul_zero]) (drift_zero _) (zero_le_one : (0:ℝ) ≤ 1)
  rw [neg_one_smul] at hB
  have he : Lp.posPart x - Lp.posPart (-x) = x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart x,Lp.coeFn_posPart (-x),Lp.coeFn_neg x,
      Lp.coeFn_sub (Lp.posPart x) (Lp.posPart (-x))] with y ha hb hn hs
    rw [hs,Pi.sub_apply,ha,hb,hn,Pi.neg_apply]
    rcases le_total 0 (x y) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  have hv := hA.sub hB
  rw [he] at hv
  rwa [show Dg = A-B from Lp.ext
    (hg.trans (hv.zeroTrace.classical dom.isOpen dom.bounded hu hz).symm)]

def wallIntegral (Ω : Set Plane) (u : Plane → ℝ) (V : Plane → Vec) :=
  ∫ x in Ω, (⟪V x,gradient u x⟫_ℝ + u x * divergence V x)

theorem wall_zero_integral (dom : Domain Ω Γ) (hu : ContDiff ℝ ∞ u)
    (h₀ : ∀ x ∈ frontier Ω, u x = 0)
    (hv : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) : wallIntegral Ω u V = 0 := by
  let h := continuous_mem dom hu.continuous
  let g := continuous_mem dom (continuous_gradient hu)
  have hg := smooth_graph dom hu h₀ h.coeFn_toLp g.coeFn_toLp
  have he := hg.zeroTrace V hv hk
  rw [wallIntegral,integral_add,add_eq_zero_iff_eq_neg]
  · refine Eq.trans (integral_congr_ae ?_) (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [g.coeFn_toLp] with x hx
      rw [hx]
    · filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
  · exact ((continuous_mem dom hv.continuous).norm.integrable_mul g.norm).mono'
      (hv.continuous.inner (continuous_gradient hu)).aestronglyMeasurable
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  · exact h.integrable_mul (continuous_mem dom (divergence_smooth hv).continuous)

end SingleControl.Injection
