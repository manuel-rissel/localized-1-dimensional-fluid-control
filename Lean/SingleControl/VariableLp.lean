module
public import SingleControl.VariableFields
public import SingleControl.EndpointRankMultipliers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Uniform paths and strong convergence of fluxes -/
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

section
variable {E : Type} [NormedAddCommGroup E]
  {f : ℝ → E} {g : ι → ℝ → E} {U : Lp E 2 (volume.restrict (Icc (0:ℝ) T))} {V' : ι → Lp E 2 (volume.restrict (Icc (0:ℝ) T))}

theorem L2limit.iff_lp (hu : ⇑U =ᵐ[τ] f) (hv : ∀ i, ⇑(V' i) =ᵐ[τ] g i) :
    L2limit T l g f ↔ Tendsto V' l (𝓝 U) := by
  have he (i : ι) : (∫ t in Icc 0 T, ‖g i t - f t‖^2) = ‖V' i - U‖^2 := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [hu,hv i,Lp.coeFn_sub (V' i) U] with t h k h'
    rw [h',Pi.sub_apply,k,h]
  unfold L2limit
  simp_rw [he]
  rw [tendsto_iff_norm_sub_tendsto_zero (f := V') (b := U)]
  refine ⟨fun h => ?_,fun h => by simpa using h.pow 2⟩
  simpa using h.sqrt

def path (f : ℝ → E) (h : ContinuousOn f (Icc (0:ℝ) T)) : C(Icc (0:ℝ) T,E) :=
  ⟨fun s => f s,continuousOn_iff_continuous_domRestrict.mp h⟩

theorem path_limit (hf : ContinuousOn f (Icc (0:ℝ) T))
    (hg : ∀ i, ContinuousOn (g i) (Icc (0:ℝ) T))
    (h : TendstoUniformlyOn g f l (Icc (0:ℝ) T)) :
    Tendsto (fun i => path (g i) (hg i)) l (𝓝 (path f hf)) := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at h
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr h

end

theorem product_limit {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Y →L[ℝ] Z) {x : X} {y : Y} {x' : ι → X} {y' : ι → Y}
    (hx : Tendsto x' l (𝓝 x)) (hy : Tendsto y' l (𝓝 y)) :
    Tendsto (fun i => A (x' i) (y' i)) l (𝓝 (A x y)) := by
  have ha : Continuous (fun w : X × Y => A w.1 w.2) :=
    (A.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (ha.tendsto _).comp (hx.prodMk_nhds hy)

end Planar.FreeControl

