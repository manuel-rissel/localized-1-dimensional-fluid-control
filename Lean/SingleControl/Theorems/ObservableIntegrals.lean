module
public import Planar.AngularExample.Axial

/-! # Physical measurements on subdomains

These additional observations are volume integrals. Restricting
an L² class to a smaller set identifies the two linear rows and the two
quadratic rows with continuous pairings. No extra regularity of the
velocity, its curl, or the subdomain boundary is needed.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Observable

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior.AngularExample (axisField)
open scoped ContDiff InnerProductSpace

variable {Ω D : Set Plane}

def circulation (D : Set Plane) (u : X Ω) : ℝ :=
  ∫ x in D, curl Ω u x

def momentum (D : Set Plane) (u : X Ω) : ℝ :=
  ∫ x in D, x.1 * val Ω u x 1 - x.2 * val Ω u x 0

def kinetic (D : Set Plane) (u : X Ω) : ℝ :=
  1 / 2 * ∫ x in D, ‖val Ω u x‖ ^ 2

def enstrophy (D : Set Plane) (u : X Ω) : ℝ :=
  1 / 2 * ∫ x in D, |curl Ω u x| ^ 2

local notation "μ" => volume.restrict Ω
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem continuous_mem (hΩ : Bornology.IsBounded Ω) {f : Plane → E}
    (hf : Continuous f) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (((hf.norm.pow 2).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure)

private theorem local_pair (hD : D ⊆ Ω) {f : Plane → E} (hf : MemLp f 2 μ)
    (g : Lp E 2 μ) :
    IntegrableOn (fun x => ⟪f x,g x⟫_ℝ) D ∧
    ⟪(hf.restrict D).toLp f, LpToLpRestrictCLM Plane E ℝ μ 2 D g⟫_ℝ =
      ∫ x in D, ⟪f x,g x⟫_ℝ := by
  let F := (hf.restrict D).toLp f
  let G := LpToLpRestrictCLM Plane E ℝ μ 2 D g
  have he : (fun x => ⟪F x,G x⟫_ℝ) =ᵐ[(μ).restrict D] (fun x => ⟪f x,g x⟫_ℝ) := by
    filter_upwards [(hf.restrict D).coeFn_toLp, LpToLpRestrictCLM_coeFn ℝ D g] with x hx hy
    exact congrArg₂ (inner ℝ) hx hy
  unfold IntegrableOn
  rw [← Measure.restrict_restrict_of_subset hD, L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) F G).congr he, integral_congr_ae he⟩

def restrictValue (D : Set Plane) (A : X Ω →L[ℝ] Lp E 2 μ) :=
  (LpToLpRestrictCLM Plane E ℝ μ 2 D).comp A

theorem constant_mem (hΩ : Bornology.IsBounded Ω) :
    MemLp (fun _ : Plane => (1 : ℝ)) 2 μ :=
  continuous_mem hΩ continuous_const

theorem axis_mem (hΩ : Bornology.IsBounded Ω) : MemLp (axisField 0) 2 μ :=
  continuous_mem hΩ (turn.continuous.comp
    (vectorEquiv.continuous.comp (continuous_id.sub continuous_const)))

theorem axis_inner (x : Plane) (u : Vec) :
    ⟪axisField 0 x,u⟫_ℝ = x.1 * u 1 - x.2 * u 0 := by
  simp [axisField, PiLp.inner_apply, Fin.sum_univ_two, vectorEquiv_apply, vector]
  ring

def circulationL (hΩ : Bornology.IsBounded Ω) (D : Set Plane) : X Ω →L[ℝ] ℝ :=
  (innerSL ℝ (((constant_mem hΩ).restrict D).toLp _)).comp (restrictValue D (curl Ω))

def momentumL (hΩ : Bornology.IsBounded Ω) (D : Set Plane) : X Ω →L[ℝ] ℝ :=
  (innerSL ℝ (((axis_mem hΩ).restrict D).toLp _)).comp (restrictValue D (val Ω))

theorem circulation_linear (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) (u : X Ω) :
    IntegrableOn (fun x => curl Ω u x) D ∧ circulationL hΩ D u = circulation D u := by
  simpa only [Real.inner_apply, one_mul, circulation, circulationL,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, restrictValue] using
    local_pair hD (constant_mem hΩ) (curl Ω u)

theorem momentum_linear (hΩ : Bornology.IsBounded Ω) (hD : D ⊆ Ω) (u : X Ω) :
    IntegrableOn (fun x => x.1 * val Ω u x 1 - x.2 * val Ω u x 0) D ∧
      momentumL hΩ D u = momentum D u := by
  simpa only [axis_inner, momentum, momentumL, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, restrictValue] using local_pair hD (axis_mem hΩ) (val Ω u)

private theorem local_square (hD : D ⊆ Ω) (g : Lp E 2 μ) :
    IntegrableOn (fun x => ‖g x‖ ^ 2) D ∧
    ‖LpToLpRestrictCLM Plane E ℝ μ 2 D g‖ ^ 2 = ∫ x in D, ‖g x‖ ^ 2 := by
  have h := local_pair hD (Lp.memLp g) g
  have he : ((Lp.memLp g).restrict D).toLp g = LpToLpRestrictCLM Plane E ℝ μ 2 D g := rfl
  simpa only [he, real_inner_self_eq_norm_sq] using h

theorem kinetic_quadratic (hD : D ⊆ Ω) (u : X Ω) :
    IntegrableOn (fun x => ‖val Ω u x‖ ^ 2) D ∧
    kinetic D u = 1 / 2 * ‖LpToLpRestrictCLM Plane Vec ℝ μ 2 D (val Ω u)‖ ^ 2 := by
  obtain ⟨hi,he⟩ := local_square hD (val Ω u)
  exact ⟨hi, congrArg (1 / 2 * ·) he.symm⟩

theorem enstrophy_quadratic (hD : D ⊆ Ω) (u : X Ω) :
    IntegrableOn (fun x => |curl Ω u x| ^ 2) D ∧
    enstrophy D u = 1 / 2 * ‖LpToLpRestrictCLM Plane ℝ ℝ μ 2 D (curl Ω u)‖ ^ 2 := by
  obtain ⟨hi,he⟩ := local_square hD (curl Ω u)
  simp only [Real.norm_eq_abs] at hi he
  exact ⟨hi, congrArg (1 / 2 * ·) he.symm⟩

end SingleControl.Theorems.Observable
