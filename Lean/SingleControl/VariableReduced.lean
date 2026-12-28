module
public import SingleControl.VariableFlux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Convergence of the representing flux for the time derivative -/
@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {κ μ ν T t : ℝ} {F G : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {z y : ℝ → Scalar Ω} {W V : ℝ → H Ω} {z₀ y₀ : Scalar Ω} {M K : ℝ}
  {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

variable {ι : Type*} {l : Filter ι} {L' : ι → ℝ → Scalar Ω →L[ℝ] H Ω}
  {F' W' : ι → ℝ → H Ω} {z' : ι → ℝ → Scalar Ω} {z₀' : ι → Scalar Ω} {ν' : ι → ℝ}
open SingleControl.EndpointRank

theorem L2limit.toLp {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {g : ι → ℝ → E}
    (h : L2limit T l g f) (hf : MemLp f 2 τ) (hg : ∀ i, MemLp (g i) 2 τ) :
    Tendsto (fun i => (hg i).toLp (g i)) l (𝓝 (hf.toLp f)) :=
  (L2limit.iff_lp hf.coeFn_toLp (fun i => (hg i).coeFn_toLp)).mp h

theorem Reduced.flux_limit (q : Reduced dom ν T L F z₀ z W) (ht : 0 < T)
    (q' : ∀ i, Reduced dom (ν' i) T (L' i) (F' i) (z₀' i) (z' i) (W' i))
    (hl : ContinuousOn L (Icc 0 T)) (hl' : ∀ i, ContinuousOn (L' i) (Icc 0 T))
    (hf : MemLp F 2 τ) (hf' : ∀ i, MemLp (F' i) 2 τ)
    (hn : Tendsto ν' l (𝓝 ν)) (hd : TendstoUniformlyOn L' L l (Icc 0 T))
    (ha : L2limit T l F' F) (hv : L2limit T l W' W)
    (hu : TendstoUniformlyOn z' z l (Icc 0 T)) :
    L2limit T l (fun i => reducedFlux dom (ν' i) (L' i) (F' i) (z' i) (W' i))
      (reducedFlux dom ν L F z W) := by
  obtain ⟨p⟩ := products dom
  have hd' := (l2_uniform hl hl' hd).toLp (continuous_mem hl) (fun i => continuous_mem (hl' i))
  have hv' := hv.toLp q.path.dissipation (fun i => (q' i).path.dissipation)
  have hu' := path_limit q.path.continuous (fun i => (q' i).path.continuous) hu
  exact (L2limit.iff_lp (q.flux_rep ht p (continuous_mem hl) hf)
    (fun i => (q' i).flux_rep ht p (continuous_mem (hl' i)) (hf' i))).mpr
      (flux_model_limit ht p.M hn hd' (ha.toLp hf hf') hv' hu')

end Planar.FreeControl

