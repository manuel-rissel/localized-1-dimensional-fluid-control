module
public import SingleControl.CalibrationMoment
public import SingleControl.PulsePlanePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Transported Dirichlet tests and the first-order normal coordinate -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

theorem taylor (hA : IsCompact A) (hξ : ContDiff ℝ ∞ ξ) :
    ∃ C ≥ 0, ∀ x ∈ A, ∀ y ∈ A,
      |ξ y-ξ x - fderiv ℝ ξ x (y-x)| ≤ C*‖y-x‖^2 := by
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall 0
  have hf : ContDiff ℝ 1 (fderiv ℝ ξ) := hξ.fderiv_right (by simp)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let C := max 0 B
  have hc : 0 ≤ C := le_max_left _ _
  refine ⟨C,hc,fun x hx y hy => ?_⟩
  let q : Plane → ℝ := fun z => ξ z - fderiv ℝ ξ x z
  have hq (z : Plane) : HasFDerivAt q (fderiv ℝ ξ z - fderiv ℝ ξ x) z :=
    (hξ.differentiable (by simp) z).hasFDerivAt.sub (fderiv ℝ ξ x).hasFDerivAt
  let S := Metric.closedBall (0:Plane) R ∩ Metric.closedBall x ‖y-x‖
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hb (z : Plane) (hz : z ∈ S) : ‖fderiv ℝ q z‖ ≤ C*‖y-x‖ := by
    rw [(hq z).fderiv]
    have hu := (convex_closedBall (0:Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable one_ne_zero z) hB (hR hx) hz.1
    exact hu.trans (mul_le_mul (le_max_right _ _) (by
      rw [← dist_eq_norm]; exact hz.2) (norm_nonneg _) hc)
  have h := hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ => (hq z).differentiableAt) hb
    ⟨hR hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hR hy,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
  rw [← Real.norm_eq_abs,map_sub,show ξ y-ξ x-(fderiv ℝ ξ x y-fderiv ℝ ξ x x) = q y-q x by
    unfold q; ring,sq,← mul_assoc]
  exact h

theorem tangent_zero (f : Frame L) (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ s, ξ (f.point s) = 0)
    (s : ℝ) (x : Plane) : fderiv ℝ ξ (f.point s) x = dot x (f.n s)*f.normal ξ s := by
  have h₀ := (hξ.differentiable (by simp) (f.point s)).hasFDerivAt.comp_hasDerivAt s (f.dpoint s)
  rw [show ξ ∘ f.point = (fun _ => 0) from funext hw] at h₀
  have he : fderiv ℝ ξ (f.point s) (f.T s) = 0 := h₀.unique (hasDerivAt_const s _)
  conv_lhs => rw [f.decompose x s,map_add,map_smul,map_smul,he,smul_zero,zero_add]
  rfl

theorem normal_norm (f : Frame L) (s : ℝ) : ‖f.n s‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  constructor <;> constructor <;> nlinarith [f.unit s,sq_nonneg (f.n s).1,sq_nonneg (f.n s).2]

def pull (S : Set Plane) (F : Plane → Plane) (ξ : Plane → ℝ) :=
  S.indicator (ξ ∘ F)

def projected (f : Frame L) (S : Set Plane) (F : Plane → Plane) (s d : ℝ) :=
  pull S F (fun y => -dot (y - f.point s) (f.n s)) (f.chart s d)

structure Moves (A S : Set Plane) (F : Plane → Plane) (ℓ M : ℝ) : Prop where
  one : 1 ≤ M
  region : MeasurableSet S
  map : Measurable F
  subset : S ⊆ interior A
  stays : MapsTo F S (interior A)
  bound : ∀ x ∈ S, ‖F x-x‖ ≤ M*ℓ

theorem Moves.distance (m : Moves A S F ℓ M) (hd : 0 ≤ d)
    (hs : f.chart s d ∈ S) : ‖F (f.chart s d)-f.point s‖ ≤ M*(ℓ+d) := by
  have he : ‖f.chart s d - f.point s‖ ≤ d := by
    rw [Frame.chart,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (normal_norm f s)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f.chart s d) _).trans
    ((add_le_add (m.bound _ hs) he).trans ?_)
  rw [mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left hd m.one)

theorem Moves.growth (m : Moves A S F ℓ M) (f : Frame L) (hℓ : 0 < ℓ)
    (s : ℝ) (hd : 0 ≤ d) : |projected f S F s d| ≤ 2*M*(ℓ+d) := by
  have hM := zero_le_one.trans m.one
  unfold projected pull
  by_cases hs : f.chart s d ∈ S
  · rw [indicator_of_mem hs,Function.comp_apply,abs_neg]
    have hb := m.distance hd hs
    have hn := normal_norm f s
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hb hn
    unfold dot
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hb.1 hn.1 (abs_nonneg _) (by positivity))
      (mul_le_mul hb.2 hn.2 (abs_nonneg _) (by positivity))).trans_eq ?_
    ring
  rw [indicator_of_notMem hs,abs_zero]
  positivity

theorem projected_measurable (m : Moves A S F ℓ M) (f : Frame L) (s : ℝ) :
    Measurable (projected f S F s) := by
  have hc : Continuous (fun y => -dot (y-f.point s) (f.n s)) := by unfold dot; fun_prop
  have hg : Continuous (f.chart s) := by unfold Frame.chart; fun_prop
  exact ((hc.measurable.comp m.map).indicator m.region).comp hg.measurable

theorem pulled_test (tube : Tube f A E δ) (hξ : ContDiff ℝ ∞ ξ)
    (hw : ∀ s, ξ (f.point s) = 0) (M : ℝ) :
    ∃ C ≥ 0, ∀ ℓ S F, Moves A S F ℓ M → ∀ s d, 0 ≤ d →
      |pull S F ξ (f.chart s d) + f.normal ξ s*projected f S F s d| ≤ C*(ℓ+d)^2 := by
  obtain ⟨C,hC,h⟩ := taylor tube.compact hξ
  refine ⟨C*M^2,by positivity,fun ℓ S F m s d hd => ?_⟩
  unfold projected pull
  by_cases hs : f.chart s d ∈ S
  · rw [indicator_of_mem hs,indicator_of_mem hs,Function.comp_apply,Function.comp_apply]
    have hx : f.point s ∈ A := by
      simpa [Frame.at_wall] using tube.chart_mem s
        (show (0:ℝ) ∈ Icc 0 (2*δ) from ⟨le_rfl,mul_nonneg (by norm_num) tube.depth.le⟩)
    have hz := h _ hx _ (interior_subset (m.stays hs))
    rw [hw,sub_zero,tangent_zero f hξ hw s] at hz
    rw [mul_neg,← sub_eq_add_neg,mul_comm (f.normal ξ s)]
    refine hz.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (m.distance hd hs) 2) hC).trans_eq ?_)
    ring
  rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero,add_zero,abs_zero]
  positivity

end SingleControl.Calibration
