module
public import SingleControl.VariableLp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Continuity of the reduced flux in the space-time energy norm -/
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

def flux_model (ht : 0 < T) (M : Multiplier Ω) (ν : ℝ) (D : Drift Ω T)
    (A V : Flux Ω T) (u : Curl Ω T) : Flux Ω T :=
  act ht (lift T M V) u - ν • V + (A + act ht D u)

theorem flux_model_limit (ht : 0 < T) (M : Multiplier Ω) {D : Drift Ω T}
    {A V : Flux Ω T} {u : Curl Ω T} {D' : ι → Drift Ω T} {A' V' : ι → Flux Ω T}
    {u' : ι → Curl Ω T} (hn : Tendsto ν' l (𝓝 ν)) (hd : Tendsto D' l (𝓝 D))
    (ha : Tendsto A' l (𝓝 A)) (hv : Tendsto V' l (𝓝 V)) (hu : Tendsto u' l (𝓝 u)) :
    Tendsto (fun i => flux_model ht M (ν' i) (D' i) (A' i) (V' i) (u' i)) l
      (𝓝 (flux_model ht M ν D A V u)) :=
  ((product_limit (act ht) (((lift T M).continuous.tendsto _).comp hv) hu).sub
    (hn.smul hv)).add (ha.add (product_limit (act ht) hd hu))

theorem drift_ae (ht : 0 < T) (hl : MemLp L 2 τ) (hz : ContinuousOn z (Icc 0 T)) :
    ⇑(act ht (hl.toLp L) (path z hz)) =ᵐ[τ] fun t => L t (z t) := by
  filter_upwards [act_ae ht (hl.toLp L) (path z hz),hl.coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with t h1 h2 h3
  rw [h1 h3,h2]
  rfl

theorem nonlinear_ae (ht : 0 < T) (p : Products dom) (hw : MemLp W 2 τ)
    (hz : ContinuousOn z (Icc 0 T)) (hg : ∀ᵐ t ∂τ, DirichletGraph (z t) (W t)) :
    ⇑(act ht (lift T p.M (hw.toLp W)) (path z hz)) =ᵐ[τ]
      fun t => advect (reconstruction dom.curl_bijective (z t)) (z t) := by
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  filter_upwards [lift_act_ae ht p.M (hw.toLp W) (path z hz),hw.coeFn_toLp,
    ae_restrict_mem measurableSet_Icc,hg] with t h1 h2 h3 h4
  rw [h1 h3,h2]
  apply Lp.ext
  filter_upwards [p.right h4 (z t),advect_ae k (reconstruction dom.curl_bijective (z t)) h4]
    with x hx hy using hx.trans hy.symm

theorem Reduced.flux_rep (q : Reduced dom ν T L F z₀ z W) (ht : 0 < T) (p : Products dom)
    (hl : MemLp L 2 τ) (hf : MemLp F 2 τ) :
    ⇑(flux_model ht p.M ν (hl.toLp L) (hf.toLp F) (q.path.dissipation.toLp W)
      (Planar.FreeControl.path z q.path.continuous)) =ᵐ[τ] reducedFlux dom ν L F z W := by
  let V := q.path.dissipation.toLp W
  let u := Planar.FreeControl.path z q.path.continuous
  let B := act ht (lift T p.M V) u
  let C := act ht (hl.toLp L) u
  let A := hf.toLp F
  filter_upwards [Lp.coeFn_add (B - ν • V) (A + C),Lp.coeFn_sub B (ν • V),
    Lp.coeFn_smul ν V,Lp.coeFn_add A C,hf.coeFn_toLp,q.path.dissipation.coeFn_toLp,
    drift_ae ht hl q.path.continuous,nonlinear_ae ht p q.path.dissipation
      q.path.continuous q.path.gradient] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change (B - ν • V + (A + C)) t = _
  rw [h₁,Pi.add_apply,h₂,Pi.sub_apply,h₃,Pi.smul_apply,h₄,Pi.add_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) h₈ (congrArg (ν • ·) h₆))
    (congrArg₂ (· + ·) h₅ h₇)

end Planar.FreeControl

