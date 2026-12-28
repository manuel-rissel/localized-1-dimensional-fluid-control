module

public import SingleControl.Theorems.AuxiliaryCosts
public import SingleControl.Theorems.AuxiliaryMesh
public import SingleControl.Theorems.AuxiliaryTrace

/-! # Bounded-domain projection, impulse and integrated estimates -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Auxiliary.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (region sample read)
open Planar.Linearised.Wall (project)
open Planar.Interior.SmoothReturn (Through)
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {D u : ℝ → Plane → Plane} {s t ν M W V δ : ℝ}

def load (dom : Domain Ω Γ) : C(region dom,Plane) →L[ℝ] H Ω :=
  (sample dom 2).comp (vectorEquiv.toContinuousLinearMap.compLeftContinuous ℝ (region dom))

def projected (dom : Domain Ω Γ) : C(region dom,Plane) →L[ℝ] Solenoidal Ω :=
  (Solenoidal Ω).orthogonalProjectionOnto.comp (load dom)

theorem projected_eq (dom : Domain Ω Γ) {w : Plane → Plane} (hw : Continuous w) :
    (projected dom (restriction (region dom) hw)).val =
      project Ω (read dom (vectorEquiv.continuous.comp hw)) := rfl

theorem projected_le (dom : Domain Ω Γ) (w : C(region dom,Plane)) :
    ‖projected dom w‖ ≤ ‖load dom‖ * ‖w‖ :=
  ((Solenoidal Ω).norm_orthogonalProjectionOnto_apply_le (load dom w)).trans
    ((load dom).le_opNorm w)

def field (dom : Domain Ω Γ) (hd : Smooth D) (r : ℝ) : Solenoidal Ω :=
  projected dom (restriction (region dom) (slice hd r).continuous)

theorem field_continuous (dom : Domain Ω Γ) (hd : Smooth D) :
    Continuous (field dom hd) :=
  (projected dom).continuous.comp (restriction_continuous (region dom) hd)

theorem exact_integral (dom : Domain Ω Γ) (hd : Smooth D) (hst : s ≤ t) :
    projected dom (restriction (region dom) (primitive_smooth hd hst).continuous) =
      ∫ r in s..t, field dom hd r := by
  rw [restriction_integral hd hst,intervalIntegral.integral_of_le hst,
    ← integral_Icc_eq_integral_Ioc]
  exact ((projected dom).integral_comp_comm
    (restriction_continuous (region dom) hd).integrableOn_Icc).symm

/-- A solenoidal, tangent auxiliary force needs no correction by projection. -/
theorem unprojected_integral (dom : Domain Ω Γ) (hd : Smooth D) (hst : s ≤ t)
    (hs : ∀ r ∈ Icc s t,
      read dom (vectorEquiv.continuous.comp (slice hd r).continuous) ∈ Solenoidal Ω) :
    (∫ r in s..t, field dom hd r).val =
      read dom (vectorEquiv.continuous.comp (primitive_smooth hd hst).continuous) := by
  let z := load dom (restriction (region dom) (primitive_smooth hd hst).continuous)
  have hz : z ∈ Solenoidal Ω := by
    unfold z
    rw [restriction_integral hd hst,← (load dom).integral_comp_comm
      (restriction_continuous (region dom) hd).integrableOn_Icc]
    exact integral_mem (isClosed_solenoidal Ω)
      ((load dom).continuous.comp (restriction_continuous (region dom) hd)) hs
  rw [← exact_integral dom hd hst]
  exact congrArg Subtype.val
    ((Solenoidal Ω).orthogonalProjectionOnto_mem_subspace_eq_self ⟨z,hz⟩)

/-- Both quantities are integrated along the actual corrected comparison path. -/
theorem cell_costs (dom : Domain Ω Γ) (hu : Smooth u) (hd : Smooth D)
    (hst : s ≤ t) (hδ : t-s ≤ δ) (hν : |ν| ≤ V) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hw : ∀ x ∈ closure Ω, ∀ r ∈ Icc s t, Through 1 (u r) x W)
    (hb : ∀ x ∈ closure Ω, ∀ r ∈ Icc s t, Through 2 (D r) x M) :
    Costs (residualRate ‖load dom‖ V W M δ) (gradientRate M δ) s t
      (∫ r in s..t, ‖field dom (change_joint hu (primitive_joint hd s) ν) r‖)
      ((∫ r in s..t, ‖gradient (region dom) (slice (corrected_joint hu hd s) r)‖) -
        ∫ r in s..t, ‖gradient (region dom) (slice hu r)‖) := by
  refine Costs.cell (cell_integral (field_continuous dom _) hst ?_)
    (gradient_integral hu hd hst hδ hM hb)
  intro r hr
  have hv := (abs_nonneg _).trans hν
  have hd' := (sub_nonneg.mpr hst).trans hδ
  refine (projected_le dom _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (load dom)))
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  exact cell_bound hd hν hM hw hb hδ r hr x x.property

end SingleControl.Theorems.Auxiliary.Wall
