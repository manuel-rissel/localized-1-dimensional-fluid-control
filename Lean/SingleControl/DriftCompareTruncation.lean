module
public import SingleControl.DriftCompareUnique
public import PDE.Spaces.Sobolev.Calculus.Composition.OpenDomainLipschitz
public import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Positive-part gradients for arbitrary H¹ scalars of nonpositive trace -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "μ" => volume.restrict Ω

open Wall.Kinetic SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev

private theorem positive_deriv (x : ℝ) :
    deriv (fun t : ℝ => max t 0) x = if 0 < x then 1 else 0 := by
  rcases lt_trichotomy 0 x with h|h|h
  · rw [ite_eq_left h]
    have he : (fun t : ℝ => max t 0) =ᶠ[𝓝 x] id :=
      (lt_mem_nhds h).mono fun _ ht => max_eq_left ht.le
    rw [he.deriv_eq,deriv_id]
  · subst x
    rw [ite_eq_right (lt_irrefl _)]
    apply deriv_zero_of_not_differentiableAt
    intro h
    apply not_differentiableAt_abs_zero
    have he : (abs : ℝ → ℝ) = (fun t => max t 0 + max t 0 - t) := by
      funext t
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht,abs_of_nonpos ht]; ring
      rw [max_eq_left ht,abs_of_nonneg ht]; ring
    rw [he]
    exact (h.add h).sub differentiableAt_id
  · rw [ite_eq_right h.not_gt]
    have he : (fun t : ℝ => max t 0) =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds h).mono fun _ ht => max_eq_right ht.le
    rw [he.deriv_eq,deriv_const]

/-- Nonpositive boundary trace in the energy formulation means that
the positive part belongs to H¹₀. No smoothness of the trace is imposed. -/
def NonpositiveTrace (z : Scalar Ω) : Prop :=
  ∃ P : H Ω, DirichletGraph (Lp.posPart z) P

theorem positive_gradient (ho : IsOpen Ω) (hz : Interior z G) {P : H Ω}
    (hp : DirichletGraph (Lp.posPart z) P) :
    ∀ᵐ x ∂μ, P x = if 0 < z x then G x else 0 := by
  obtain ⟨u,hu,hg⟩ := exists_of_weakGradient
    ((Lp.memLp z).comp_measurePreserving (inverse_volume ho))
    (velocity_memLp ho G) (hz.weak ho)
  have h₁ : (fun x => Lp.posPart z (vectorEquiv.symm x)) =ᵐ[volume.restrict (region Ω)]
      ((fun t : ℝ => max t 0) ∘ baseRepresentative u) := by
    refine ((inverse_volume ho).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_posPart z)).trans ?_
    filter_upwards [hu] with x hx
    simp [hx]
  have h₂ (i : Fin 2) : (fun x => P (vectorEquiv.symm x) i) =ᵐ[volume.restrict (region Ω)]
      (fun x => if 0 < z (vectorEquiv.symm x) then G (vectorEquiv.symm x) i else 0) := by
    have hw := hasWeakDerivativeOn_comp_lipschitz_on (region_open ho)
      Lp.lipschitzWith_pos_part u i
    apply HasWeakDerivativeOn.unique_ae (region_open ho) (hp.weak_gradient ho i)
    refine hw.congr_ae h₁.symm ?_
    filter_upwards [hu,hg,wkpGradientCLM_apply_ae u] with x hv hx hi
    rw [positive_deriv,hv,Function.comp_apply,← hi i,hx]
    split <;> simp
  have h₃ (i : Fin 2) : ∀ᵐ x ∂μ, P x i = if 0 < z x then G x i else 0 := by
    simpa [Function.comp_def,Filter.EventuallyEq] using (coord_volume ho).quasiMeasurePreserving.ae_eq_comp (h₂ i)
  filter_upwards [ae_all_iff.mpr h₃] with x hx
  ext i
  rw [hx]
  split <;> rfl

end SingleControl.DriftCompare
