module

public import SingleControl.Theorems.RankTransportODE
public import SingleControl.Theorems.CountingPeriodicRank
public import ControlFoundations.DistributionScalarBounds
public import ControlFoundations.AdjointScalarTransport

/-! # Signed Euler evolution on the actual periodic L² tests -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RankTransport
open Set Filter FlowAnalysis ControlFoundations
open TorusFourier RealSmoothSobolev PhysicalPhaseSpace
open AdjointScalar (scalars encode curl velocity velocity_div)
open DistributionScalarGroup (U U_zero U_add U_inv U_bound U_velocity scalar_generator)
open DistributionCancel (transport transport_lie)
open Counting (periodicL2 smoothImage periodicVorticities periodic_smooth)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {Y : SmoothField} {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {ω : Set Torus} {q : ℝ → scalars} {t : ℝ}

/-- The signed scalar generator in the periodic L² norm. -/
def scalarRate (Y : SmoothField) (p : scalars) :=
  -(transport Y p + transport (velocity p) (curl Y))

theorem signed_derivative (hY : Y ∈ solenoidalFields) (p : scalars) (r : ℝ) :
    HasDerivAt (fun s => smoothImage (U Y hY s p))
      (smoothImage (scalarRate Y (U Y hY r p))) r := by
  have h := scalar_generator Y hY p 0 r
  rw [hasDerivAt_iff_tendsto] at h ⊢
  exact h

/-- Joint continuity on a moving smooth family measured only in L². -/
theorem signed_tendsto {ι : Type} {l : Filter ι} {s : ι → ℝ} {f : ι → scalars}
    {p : scalars} (hY : Y ∈ solenoidalFields)
    (hs : Tendsto s l (𝓝 t)) (hf : Tendsto (fun i => smoothImage (f i)) l (𝓝 (smoothImage p))) :
    Tendsto (fun i => smoothImage (U Y hY (s i) (f i))) l (𝓝 (smoothImage (U Y hY t p))) := by
  obtain ⟨C,_,hC⟩ := U_bound Y hY 0 (|t|+1)
  have ht := hs.abs.eventually (gt_mem_nhds (show |t| < |t|+1 by linarith))
  have h0 : Tendsto (fun i => smoothImage (U Y hY (s i) (f i - p))) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i => C * ‖smoothImage (f i - p)‖) ?_ ?_
    · filter_upwards [ht] with i hi using hC _ (le_of_lt hi) _
    simpa only [map_sub,sub_self,norm_zero,mul_zero] using
      (hf.sub (tendsto_const_nhds (x := smoothImage p))).norm.const_mul C
  have hh := ((signed_derivative hY p t).continuousAt.tendsto).comp hs
  simpa only [Function.comp_def,map_sub,sub_add_cancel,zero_add] using h0.add hh

/-- Express the moving derivative in the coordinates at time zero.
Subtracting the reverse homogeneous orbit leaves the inhomogeneous source. -/
theorem signed_moving (hY : Y ∈ solenoidalFields) {p : scalars}
    (hq : HasDerivAt (fun r => smoothImage (q r)) (smoothImage p) t) :
    HasDerivAt (fun r => smoothImage (U Y hY r (q r)))
      (smoothImage (U Y hY t (p + scalarRate Y (q t)))) t := by
  have hi : HasDerivAt (fun r : ℝ => t-r) (-1) t := (hasDerivAt_id' t).const_sub t
  have h := (signed_derivative hY (q t) (t-t)).scomp t hi
  rw [sub_self,U_zero,neg_one_smul] at h
  have hd := hq.fun_sub h
  rw [sub_neg_eq_add,← map_add] at hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have hs : Tendsto (fun r : ℝ => t+r) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add
      (show Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds)
  let f (r : ℝ) := r⁻¹ • (q (t+r) - U Y hY (t-(t+r)) (q t))
  have hf : Tendsto (fun r => smoothImage (f r)) (𝓝[≠] 0)
      (𝓝 (smoothImage (p + scalarRate Y (q t)))) := by
    simpa only [f,Function.comp_def,sub_self,U_zero,sub_zero,map_smul,map_sub] using hd
  refine (signed_tendsto hY hs hf).congr' ?_
  filter_upwards with r
  change smoothImage (U Y hY (t+r) (f r)) =
    r⁻¹ • (smoothImage (U Y hY (t+r) (q (t+r))) - smoothImage (U Y hY t (q t)))
  unfold f
  rw [map_smul,map_sub,← U_add,add_sub_cancel,map_smul,map_sub]

end SingleControl.Theorems.RankTransport
