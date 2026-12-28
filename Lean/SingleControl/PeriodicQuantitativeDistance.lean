module
public import SingleControl.PeriodicQuantitativeDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Passage to limits in squared physical Sobolev distances -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

open ControlFoundations ControlFoundations.Registry ControlFoundations.EnergyApproximation
open ControlFoundations.SobolevObservations (H forget)
open Planar.Extras.TorusData Planar.PeriodicData TorusEvolution
variable {k : ℕ} {x y : L2} {u v f g : ℝ → L2}

def point (j : ℕ) (x : L2) := hsNorm j x ^ 2

def integralSq (j : ℕ) (b T : ℝ) (u : ℝ → L2) := ∫ t in Icc b T, point j (u t)

def cost (j : ℕ) (b T : ℝ) (u v : ℝ → L2) := integralSq j b T (fun t => u t - v t)

def pointLift (hx : MemHs j x) : H j := ⟨x,(SobolevNorm.memHs_iff_subspace _ _).mp hx⟩

theorem pointLift_lim {X : ℕ → L2} (hx : MemHs j x) (hX : ∀ n, MemHs j (X n))
    (he : Tendsto (fun n => hsNorm j (X n - x)) atTop (𝓝 0)) :
    Tendsto (fun n => pointLift (hX n)) atTop (𝓝 (pointLift hx)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos period_pos hε))] with n hn
  change hsNorm j (forget j (pointLift (hX n)) - forget j (pointLift hx)) < _ at hn
  rw [hs_dist] at hn
  exact (mul_lt_mul_iff_right₀ period_pos).mp hn

theorem point_lim {X : ℕ → L2} (hx : MemHs j x) (hX : ∀ n, MemHs j (X n))
    (he : Tendsto (fun n => hsNorm j (X n - x)) atTop (𝓝 0)) :
    Tendsto (fun n => point j (X n)) atTop (𝓝 (point j x)) := by
  have h (w : L2) (hw : MemHs j w) : point j w = (period * ‖pointLift hw‖)^2 :=
    congrArg (fun t : ℝ => t^2) (ForceBochner.norm_eq j (pointLift hw))
  simp only [h x hx,fun n => h (X n) (hX n)]
  exact (((pointLift_lim hx hX he).norm).const_mul period).pow 2

theorem gap_lim {X Y : ℕ → L2}
    (hx : MemHs j x) (hX : ∀ n, MemHs j (X n))
    (he : Tendsto (fun n => hsNorm j (X n - x)) atTop (𝓝 0))
    (hy : MemHs j y) (hY : ∀ n, MemHs j (Y n))
    (hf : Tendsto (fun n => hsNorm j (Y n - y)) atTop (𝓝 0)) :
    Tendsto (fun n => point j (X n - Y n)) atTop (𝓝 (point j (x-y))) := by
  have h (a b : L2) (ha : MemHs j a) (hb : MemHs j b) :
      point j (a-b) = (period * dist (pointLift ha) (pointLift hb))^2 :=
    congrArg (fun t : ℝ => t^2) (hs_dist (pointLift ha) (pointLift hb))
  simp only [h x y hx hy,fun n => h (X n) (Y n) (hX n) (hY n)]
  exact (((pointLift_lim hx hX he).dist (pointLift_lim hy hY hf)).const_mul period).pow 2

local notation "τ" => volume.restrict (Icc b T)

theorem path_lim {U : ℕ → ℝ → L2} (hu : Square j τ u) (hU : ∀ n, Square j τ (U n))
    (he : Tendsto (fun n => cost j b T (U n) u) atTop (𝓝 0)) :
    ∃ (w : Path (H j) b T) (W : ℕ → Path (H j) b T),
      ((fun t => forget j (w t)) =ᵐ[τ] u) ∧
      (∀ n, (fun t => forget j (W n t)) =ᵐ[τ] U n) ∧ Tendsto W atTop (𝓝 w) := by
  obtain ⟨w,hw⟩ := square_lift hu
  choose W hW using fun n => square_lift (hU n)
  refine ⟨w,W,hw,hW,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hp := mul_pos (sq_pos_of_pos period_pos) (sq_pos_of_pos hε)
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  change cost j b T (U n) u < _ at hn
  unfold cost integralSq point at hn
  rw [path_error (hW n) hw] at hn
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)).mp hn)

theorem cost_lim {U V : ℕ → ℝ → L2}
    (hu : Square j τ u) (hU : ∀ n, Square j τ (U n))
    (he : Tendsto (fun n => cost j b T (U n) u) atTop (𝓝 0))
    (hv : Square j τ v) (hV : ∀ n, Square j τ (V n))
    (hf : Tendsto (fun n => cost j b T (V n) v) atTop (𝓝 0)) :
    Tendsto (fun n => cost j b T (U n) (V n)) atTop (𝓝 (cost j b T u v)) := by
  obtain ⟨w,W,hw,hW,hl⟩ := path_lim hu hU he
  obtain ⟨z,Z,hz,hZ,hk⟩ := path_lim hv hV hf
  unfold cost integralSq point
  simp only [path_error hw hz,fun n => path_error (hW n) (hZ n)]
  exact ((hl.dist hk).pow 2).const_mul _

theorem integral_lim {U : ℕ → ℝ → L2}
    (hu : Square j τ u) (hU : ∀ n, Square j τ (U n))
    (he : Tendsto (fun n => cost j b T (U n) u) atTop (𝓝 0)) :
    Tendsto (fun n => integralSq j b T (U n)) atTop (𝓝 (integralSq j b T u)) := by
  obtain ⟨w,W,hw,hW,hl⟩ := path_lim hu hU he
  have h (z : Path (H j) b T) (v : ℝ → L2) (hz : (fun t => forget j (z t)) =ᵐ[τ] v) :
      integralSq j b T v = period^2 * ‖z‖^2 := by
    have h₀ : (fun t => forget j ((0 : Path (H j) b T) t)) =ᵐ[τ] (fun _ => (0 : L2)) := by
      filter_upwards [Lp.coeFn_zero (H j) 2 τ] with t ht
      change (0 : Path (H j) b T) t = (0 : H j) at ht
      rw [ht,map_zero]
    simpa only [integralSq,point,sub_zero,dist_zero_right] using path_error hz h₀
  simp only [h w u hw,fun n => h (W n) (U n) (hW n)]
  exact (hl.norm.pow 2).const_mul _

end SingleControl.PeriodicQuantitative
