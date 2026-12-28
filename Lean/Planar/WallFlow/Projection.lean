module

public import Planar.InteriorProof.MovingFlow
public import Boundary.WallDepth

/-! # Nonautonomous transport in a domain with wall

Adapted under Apache-2.0. See NOTICE for attribution.
The cutoff is defined on the product of time and space.
-/

@[expose] public noncomputable section
namespace Planar.Interior.WallFlow
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open WallDepth (wallNormal)
open FlowAnalysis.PhysicalStress (clm_apply_coordinates)
open SmoothFlow Passage

/-- The velocity is tangent at every boundary point for the given times. -/
def Tangent (dom : Domain Ω Γ) (S : ℝ) (V : ℝ → Plane → Plane) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω,
    (V t x).1 * wallNormal dom x 0 + (V t x).2 * wallNormal dom x 1 = 0

theorem normal_unit (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ frontier Ω) :
    (wallNormal dom x 0)^2 + (wallNormal dom x 1)^2 = 1 := by
  obtain ⟨ρ,hρ,h0,hn,hr⟩ := dom.smooth x hx
  have h : ‖wallNormal dom x‖ = 1 := by
    rw [WallDepth.wallNormal_eq dom hx hρ h0 hn hr,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have h' := congrArg (· ^ 2) h
  simpa [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs] using h'

def project (ρ : Plane → ℝ) (x v : Plane) : Plane :=
  let a := fderiv ℝ ρ x (1,0)
  let b := fderiv ℝ ρ x (0,1)
  (a^2+b^2) • v - (fderiv ℝ ρ x v) • (a,b)

theorem tangent_project (ρ : Plane → ℝ) (x v : Plane) :
    fderiv ℝ ρ x (project ρ x v) = 0 := by
  unfold project
  simp only [map_sub,map_smul,smul_eq_mul]
  rw [clm_apply_coordinates (fderiv ℝ ρ x) (fderiv ℝ ρ x (1,0), fderiv ℝ ρ x (0,1))]
  simp only [smul_eq_mul]
  ring

theorem project_smooth {ρ : Plane → ℝ} {V : ℝ → Plane → Plane}
    (hρ : ContDiff ℝ ∞ ρ) (hv : ContDiff ℝ ∞ (Function.uncurry V)) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => project ρ p.2 (V p.1 p.2)) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × Plane => fderiv ℝ ρ p.2) :=
    (hρ.fderiv_right (by simp)).comp contDiff_snd
  have a := h.clm_apply (contDiff_const (c := ((1,0) : Plane)))
  have b := h.clm_apply (contDiff_const (c := ((0,1) : Plane)))
  exact (((a.pow 2).add (b.pow 2)).smul hv).sub ((h.clm_apply hv).smul (a.prodMk b))

variable {S : ℝ} {V : ℝ → Plane → Plane}

theorem suspend (dom : Domain Ω Γ) (S : ℝ)
    (hv : ContDiff ℝ ∞ (Function.uncurry V)) :
    ∃ Z : VectorField (ℝ × Plane),
      (∀ p, (Z.value p).1 = 1) ∧
      (∀ t ∈ Icc 0 S, ∀ x ∈ closure Ω, (Z.value (t,x)).2 = V t x) ∧
      ∀ t x, ∃ c : ℝ, (Z.value (t,x)).2 = c • V t x := by
  let I := Icc 0 S ×ˢ closure Ω
  have hi : IsCompact I := isCompact_Icc.prod dom.bounded.isCompact_closure
  obtain ⟨χ,hχ,hc,_,he,_⟩ := smooth_restriction hi isOpen_univ (subset_univ _)
    (f := fun _ => (1:ℝ)) contDiffOn_const
  let f := fun p : ℝ × Plane => χ p • ((0:ℝ), V p.1 p.2)
  have hf : ContDiff ℝ ∞ f := hχ.smul (contDiff_const.prodMk hv)
  have hcf : HasCompactSupport f :=
    hc.smul_right (f' := fun p : ℝ × Plane => ((0:ℝ), V p.1 p.2))
  obtain ⟨Z,hZ⟩ := constant_plus_compact hf hcf (1,0)
  refine ⟨Z,fun p => ?_,fun t ht x hx => ?_,fun t x => ⟨χ (t,x),?_⟩⟩
  · simp [hZ,f]
  · have h : χ (t,x) = 1 := he (show (t,x) ∈ I from ⟨ht,hx⟩)
    simp [hZ,f,h]
  · simp [hZ,f]

theorem wall_field (dom : Domain Ω Γ) (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (ht : Tangent dom S V) :
    ∃ (W : VectorField (ℝ × Plane)) (ρ : Plane → ℝ),
      (∀ p, (W.value p).1 = 1) ∧ (∀ t ∈ Icc 0 S, ∀ x ∈ frontier Ω, (W.value (t,x)).2 = V t x) ∧
      ContDiff ℝ ∞ ρ ∧ (∀ x, x ∈ Ω ↔ ρ x < 0) ∧
      ∀ p : ℝ × Plane, fderiv ℝ ρ p.2 (W.value p).2 = 0 := by
  obtain ⟨ρ,hs,_,hr,hn⟩ := dom.wall_function
  obtain ⟨W,hw,hw',hb⟩ := suspend (V := fun t x => project ρ x (V t x))
    dom S (project_smooth hs hv)
  refine ⟨W,ρ,hw,?_,hs,hr,?_⟩
  · intro t h x hx
    have h0 := ht t h x hx
    have h1 := normal_unit dom hx
    rw [← (hn _ hx).2,gradient_zero,gradient_one] at h0 h1
    have he : fderiv ℝ ρ x (V t x) = 0 := by
      rw [clm_apply_coordinates]
      exact h0
    rw [hw' t h x hx.1]
    simp only [project,h1,he,zero_smul,one_smul,sub_zero]
  · rintro ⟨t,x⟩
    obtain ⟨c,hc⟩ := hb t x
    rw [hc,map_smul,tangent_project,smul_zero]

end Planar.Interior.WallFlow
