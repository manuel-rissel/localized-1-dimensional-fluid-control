module
public import SingleControl.FreeEvolution
public import Boundary.TimeIncrement
public import Boundary.AllTests

/-! # The free equation with arbitrary tangent H¹ tests -/
@[expose] public noncomputable section
namespace SingleControl.WeakVelocity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {K ν T : ℝ} {x : H Ω} {F U : ℝ → H Ω} {w : ℝ → X Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def rhs (ν : ℝ) (F : ℝ → H Ω) (w : ℝ → X Ω) (v : X Ω) (t : ℝ) :=
  ⟪val Ω v,F t⟫_ℝ - ν * ⟪curl Ω v,curl Ω (w t)⟫_ℝ +
    ∑ j : Fin 2, ∫ x in Ω, ⟪v.val j.succ x,val Ω (w t) x j • val Ω (w t) x⟫_ℝ

theorem identity (l : VelocityInterpolation Ω K) (v : X Ω) :
    rhs ν F w v = fun t => velocityRHS l ν F w t v := by
  funext t
  rw [rhs,velocityRHS_apply,convectionForm,sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l.row_ae j (w t) (w t)] with x hx
  rw [hx]

structure Equation (ν T : ℝ) (x : H Ω) (F U : ℝ → H Ω) (w : ℝ → X Ω) : Prop where
  continuous : ContinuousOn U (Icc 0 T)
  initial : U 0 = x
  tangent : ∀ t ∈ Icc 0 T, U t ∈ Solenoidal Ω
  energy : MemLp w 2 (volume.restrict (Icc (0:ℝ) T))
  agrees : U =ᵐ[volume.restrict (Icc (0:ℝ) T)] fun t => val Ω (w t)
  weak : ∀ (v : X Ω) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo 0 T →
    (∫ t in Ioo 0 T, deriv χ t * ⟪val Ω v,U t⟫_ℝ + χ t * rhs ν F w v t) = 0

theorem evaluate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 τ) (v : E) :
    IntegrableOn (fun t => D t v) (Icc 0 T) :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hd.integrable (by norm_num))

theorem integrable (l : VelocityInterpolation Ω K) (hf : MemLp F 2 τ)
    (hu : ContinuousOn U (Icc 0 T)) (hw : MemLp w 2 τ)
    (he : U =ᵐ[τ] fun t => val Ω (w t)) (v : X Ω) :
    IntegrableOn (fun t => velocityRHS l ν F w t v) (Icc 0 T) := by
  obtain ⟨E,hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hb : ∀ᵐ t ∂τ, ‖val Ω (w t)‖ ≤ E := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht hm
    rw [← ht]
    exact hE t hm
  exact evaluate (E := X Ω) (velocityRHS_memLp l ν hw hf hb) v

end SingleControl.WeakVelocity

