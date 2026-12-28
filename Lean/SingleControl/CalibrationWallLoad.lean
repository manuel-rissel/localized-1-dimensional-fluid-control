module
public import SingleControl.CalibrationFour
public import SingleControl.ConeFrameEffective
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The effective full-wall correction as a load -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {T : ℝ}

open Planar.ArcControl

def scaled {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    (r : Lp ℝ 2 (time T)) : Lp X 2 (time T) :=
  (ContinuousLinearMap.toSpanSingleton ℝ x).compLp r

theorem scaled_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    (r : Lp ℝ 2 (time T)) : ‖scaled x r‖ ≤ ‖x‖ * ‖r‖ := by
  simpa only [scaled,ContinuousLinearMap.norm_toSpanSingleton] using
    (ContinuousLinearMap.toSpanSingleton ℝ x).norm_compLp_le r

theorem scaled_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    (r : Lp ℝ 2 (time T)) : ⇑(scaled x r) =ᵐ[time T] fun t => r t • x :=
  (ContinuousLinearMap.toSpanSingleton ℝ x).coeFn_compLp r

variable {a b L δ : ℝ} {E : Set Plane} {f : Frame L}

def errorLoad (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (e : Wall L)
    (r : Lp ℝ 2 (time T)) : Load (interior A) T :=
  scaled ((wallLoad tube dom e).comp (curl (interior A))) r

theorem error_size (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (e : Wall L)
    (r : Lp ℝ 2 (time T)) :
    ‖errorLoad tube dom e r‖ ≤ ‖wallLoad tube dom‖ * ‖e‖ * ‖curl (interior A)‖ * ‖r‖ := by
  refine (scaled_norm ((wallLoad tube dom e).comp (curl (interior A))) r).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((wallLoad tube dom).le_opNorm e) (norm_nonneg (curl (interior A))))

variable {c : Arcs (interior A) Γ} {y : Cone.Rough.BoundaryData c}

def targetLoad (dom : Domain (interior A) Γ) (g : Signals c T) : Load (interior A) T :=
  wallMap (interior A) T 1 (wallSignal dom c T g)

theorem target_rate {r : Lp ℝ 2 (time T)} {g : Signals c T}
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (e : Wall L) (b₀ : ℝ → ℝ) (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator b₀)
    (hg : ⇑g =ᵐ[time T] (Ioc a b).indicator (fun t => b₀ t • y)) (z : X (interior A)) :
    ∀ᵐ t ∂time T, (targetLoad dom g + errorLoad tube dom e r) t z =
      (Ioc a b).indicator (fun t => b₀ t * (functional dom y (curl (interior A) z) +
        wallLoad tube dom e (curl (interior A) z))) t := by
  have he : ⇑(errorLoad tube dom e r) =ᵐ[time T] fun t => r t • ((wallLoad tube dom e).comp (curl (interior A))) :=
    scaled_eq _ _
  filter_upwards [wallMap_ae 1 (wallSignal dom c T g),wallSignal_ae dom g,
    Lp.coeFn_add (targetLoad dom g) (errorLoad tube dom e r),hg,hr,he]
    with t ht hw ha hg hr he
  rw [ha,Pi.add_apply,add_apply,targetLoad,ht z,one_mul,← dual_eval,hw,insertion_eq,hg,he,hr,smul_apply]
  change _ + ((Ioc a b).indicator b₀ t) * wallLoad tube dom e (curl (interior A) z) = _
  by_cases h : t ∈ Ioc a b
  · simp only [indicator_of_mem h,real_inner_smul_left,mul_add,functional_curl]
  simp [h]

end SingleControl.Calibration
