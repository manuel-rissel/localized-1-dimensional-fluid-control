module
public import SingleControl.TorusEvolutionClasses
import Mathlib.Tactic.Positivity

/-! # Lifting stability to both norms of the path space -/

@[expose] public noncomputable section
namespace SingleControl.TorusEvolution
open Set MeasureTheory Filter FlowAnalysis ControlFoundations ControlFoundations.Registry
open Planar.Extras.TorusData
open scoped Topology
variable {ν T R : ℝ} {j m : ℕ}

open Planar.PeriodicData
open ControlFoundations.SobolevObservations (H forget)
attribute [local irreducible] TorusSobolev.HasOrder
variable {a b s t : ℝ}

abbrev Trace (j : ℕ) (a b : ℝ) := C(Icc a b, H j)
abbrev Gradient (j : ℕ) (a b : ℝ) := Path (H (j+1)) a b

structure Reads (u : ℝ → L2) (v : Trace j a b) (w : Gradient j a b) : Prop where
  value : ∀ t : Icc a b, forget j (v t) = u t
  gradient : (fun t => forget (j+1) (w t)) =ᵐ[volume.restrict (Icc a b)] u

theorem read_exists {u : ℝ → L2} (hu : StrongOn j a b u) :
    ∃ (v : Trace j a b) (w : Gradient j a b), Reads u v w := by
  obtain ⟨w,hw⟩ := square_lift hu.square
  obtain ⟨f,hf,he⟩ := hu.1
  exact ⟨⟨fun t => f t,continuousOn_iff_continuous_domRestrict.mp hf⟩,w,
    fun t => he _ t.property,hw⟩

theorem hs_dist (x y : H j) : hsNorm j (forget j x - forget j y) = period * dist x y := by
  rw [← map_sub,SobolevObservations.hsNorm_eq,dist_eq_norm]

theorem stability_paths {u : ℝ → L2} {v : Trace j a b} {w : Gradient j a b}
    {U : ℕ → ℝ → L2} {V : ℕ → Trace j a b} {W : ℕ → Gradient j a b}
    (h : Reads u v w) (h' : ∀ n, Reads (U n) (V n) (W n)) (hs : Stable j a b U u) :
    Tendsto V atTop (𝓝 v) ∧ Tendsto W atTop (𝓝 w) := by
  constructor
  · apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hs.1 (period*ε) (mul_pos period_pos hε)] with n hn
    intro t
    have he := hn t t.property
    rw [← (h' n).value t,← h.value t,hs_dist] at he
    rw [dist_comm]
    exact (mul_lt_mul_iff_right₀ period_pos).mp he
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp := mul_pos (sq_pos_of_pos period_pos) (sq_pos_of_pos hε)
    filter_upwards [hs.2.eventually (gt_mem_nhds hp)] with n hn
    change (∫ t in Icc a b, hsNorm (j+1) (U n t - u t)^2) < _ at hn
    rw [path_error (h' n).gradient h.gradient] at hn
    exact (sq_lt_sq₀ dist_nonneg hε.le).mp
      ((mul_lt_mul_iff_right₀ (sq_pos_of_pos period_pos)).mp hn)

theorem paths_stability {u : ℝ → L2} {v : Trace j a b} {w : Gradient j a b}
    {U : ℕ → ℝ → L2} {V : ℕ → Trace j a b} {W : ℕ → Gradient j a b}
    (h : Reads u v w) (h' : ∀ n, Reads (U n) (V n) (W n))
    (hv : Tendsto V atTop (𝓝 v)) (hw : Tendsto W atTop (𝓝 w)) :
    Stable j a b U u := by
  constructor
  · intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv (ε/period) (div_pos hε period_pos)] with n hn
    intro t ht
    rw [← (h' n).value ⟨t,ht⟩,← h.value ⟨t,ht⟩,hs_dist]
    exact (lt_div_iff₀' period_pos).mp ((ContinuousMap.dist_apply_le_dist _).trans_lt hn)
  · have ht := ((tendsto_iff_dist_tendsto_zero.mp hw).pow 2).const_mul (period^2)
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at ht
    exact ht.congr fun n => (path_error (h' n).gradient h.gradient).symm

theorem load_tendsto {F : ℕ → Load j T} {f : Load j T} (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => ∫ t in Icc 0 T, hsNorm j (force (F n) t - force f t)^2) atTop (𝓝 0) := by
  have ht := ((tendsto_iff_dist_tendsto_zero.mp hf).pow 2).const_mul (period^2)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at ht
  exact ht.congr fun n => (load_error _ _).symm

end SingleControl.TorusEvolution
