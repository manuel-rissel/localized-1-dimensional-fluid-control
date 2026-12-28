module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.ModeSystem
public import Boundary.ModeBasis

/-!
# Construction of the mode equations

Restrict the physical diffusion form and the product of two velocities to
the finite jet space. Continuity of the resulting multilinear forms then
follows from finite dimensionality. No dimension-independent estimate for
the norm of the convection operator is needed in the energy argument.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory FlowAnalysis.FiniteGalerkinODE
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K : ℝ}

namespace VelocityInterpolation
variable (l : VelocityInterpolation Ω K)

theorem row_add_left (i : Fin 2) (u v w : X Ω) :
    l.row i (u+v) w = l.row i u w + l.row i v w := by
  apply Lp.ext
  filter_upwards [l.row_ae i (u+v) w,l.row_ae i u w,l.row_ae i v w,
    Lp.coeFn_add (l.row i u w) (l.row i v w),Lp.coeFn_add (val Ω u) (val Ω v)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,map_add,h₅,Pi.add_apply,PiLp.add_apply,add_smul]

theorem row_smul_left (i : Fin 2) (c : ℝ) (u w : X Ω) :
    l.row i (c • u) w = c • l.row i u w := by
  apply Lp.ext
  filter_upwards [l.row_ae i (c • u) w,l.row_ae i u w,
    Lp.coeFn_smul c (l.row i u w),Lp.coeFn_smul c (val Ω u)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,h₂,map_smul,h₄,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_smul]

theorem row_add_right (i : Fin 2) (u v w : X Ω) :
    l.row i u (v+w) = l.row i u v + l.row i u w := by
  apply Lp.ext
  filter_upwards [l.row_ae i u (v+w),l.row_ae i u v,l.row_ae i u w,
    Lp.coeFn_add (l.row i u v) (l.row i u w),Lp.coeFn_add (val Ω v) (val Ω w)]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,map_add,h₅,Pi.add_apply,smul_add]

theorem row_smul_right (i : Fin 2) (c : ℝ) (u v : X Ω) :
    l.row i u (c • v) = c • l.row i u v := by
  apply Lp.ext
  filter_upwards [l.row_ae i u (c • v),l.row_ae i u v,
    Lp.coeFn_smul c (l.row i u v),Lp.coeFn_smul c (val Ω v)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₃,Pi.smul_apply,h₂,map_smul,h₄,Pi.smul_apply,smul_comm]

end VelocityInterpolation

namespace ModeSystem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def bilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → E → F)
    (ha : ∀ u v w, f (u+v) w = f u w + f v w)
    (hs : ∀ (c : ℝ) u v, f (c • u) v = c • f u v)
    (ha' : ∀ u v w, f u (v+w) = f u v + f u w)
    (hs' : ∀ (c : ℝ) u v, f u (c • v) = c • f u v) : E →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mk₂ ℝ f ha hs ha' hs'))

variable (jet : E →L[ℝ] X Ω) (l : VelocityInterpolation Ω K)

private def viscous (ν : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  bilinear (fun u v => ν * ⟪curl Ω (jet v),curl Ω (jet u)⟫_ℝ)
    (by intros; rw [map_add,map_add,inner_add_right,mul_add])
    (by intros; rw [map_smul,map_smul,real_inner_smul_right,smul_eq_mul,mul_left_comm])
    (by intros; rw [map_add,map_add,inner_add_left,mul_add])
    (by intros; rw [map_smul,map_smul,real_inner_smul_left,smul_eq_mul,mul_left_comm])

private def testForm (u v : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => convectionForm l (jet u) (jet v) (jet w)
      map_add' := by
        intro w z
        simp only [map_add,convectionForm,Submodule.coe_add,PiLp.add_apply,inner_add_left,
          Finset.sum_add_distrib,neg_add]
      map_smul' := by
        intro c w
        simp only [RingHom.id_apply,map_smul,convectionForm,Submodule.coe_smul,PiLp.smul_apply,
          real_inner_smul_left,← Finset.mul_sum,smul_eq_mul,mul_neg] }

private theorem testForm_apply (u v w : E) :
    testForm jet l u v w = convectionForm l (jet u) (jet v) (jet w) := rfl

private def transport : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  bilinear (testForm jet l)
    (by
      intro u v w
      apply ContinuousLinearMap.ext
      intro z
      simp only [add_apply,testForm_apply,map_add,convectionForm,
        l.row_add_left,inner_add_right,Finset.sum_add_distrib,neg_add])
    (by
      intro c u v
      apply ContinuousLinearMap.ext
      intro w
      simp only [smul_apply,testForm_apply,map_smul,convectionForm,
        l.row_smul_left,real_inner_smul_right,← Finset.mul_sum,smul_eq_mul,mul_neg])
    (by
      intro u v w
      apply ContinuousLinearMap.ext
      intro z
      simp only [add_apply,testForm_apply,map_add,convectionForm,
        l.row_add_right,inner_add_right,Finset.sum_add_distrib,neg_add])
    (by
      intro c u v
      apply ContinuousLinearMap.ext
      intro w
      simp only [smul_apply,testForm_apply,map_smul,convectionForm,
        l.row_smul_right,real_inner_smul_right,← Finset.mul_sum,smul_eq_mul,mul_neg])

private theorem viscous_apply (ν : ℝ) (u v : E) :
    viscous jet ν u v = ν * ⟪curl Ω (jet v),curl Ω (jet u)⟫_ℝ := rfl

private theorem transport_apply (u v w : E) :
    transport jet l u v w = convectionForm l (jet u) (jet v) (jet w) := rfl

private def bilinearBound {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : V →L[ℝ] V →L[ℝ] F) :
    {C : ℝ // 0 ≤ C ∧ ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖} :=
  ⟨‖B‖, B.opNorm_nonneg, B.le_opNorm₂⟩

set_option maxHeartbeats 800000 in
private def finiteSystem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (J : V →L[ℝ] X Ω) (l : VelocityInterpolation Ω K)
    (hl : SkewTransport l) {ν : ℝ} (hν : 0 < ν) : VariationalGalerkinSystem V where
  diffusion := viscous J ν
  convection := transport J l
  convectionBound := (bilinearBound (transport J l)).val
  convectionBound_nonneg := (bilinearBound (transport J l)).property.1
  convection_norm_le := (bilinearBound (transport J l)).property.2
  diffusion_nonneg := fun u => by
    rw [viscous_apply,real_inner_self_eq_norm_sq]
    exact mul_nonneg hν.le (sq_nonneg _)
  convection_skew := fun u v w => by
    rw [transport_apply,transport_apply]
    exact hl _ _ _

end ModeSystem

open ModeSystem in
/-- A Galerkin system on precisely the selected velocity modes. The
physical skew identity gives cancellation without a truncation error. -/
theorem Domain.mode_system (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (hl : SkewTransport l)
    {ν : ℝ} (hν : 0 < ν) (s : Finset m.ι) : Nonempty (ModeSystem h m l ν s) := by
  obtain ⟨j,jet,hval,hmem,hout⟩ := h.mode_basis m s
  exact ⟨⟨j,jet,finiteSystem jet l hl hν,hval,hmem,hout,
    viscous_apply jet ν,transport_apply jet l⟩⟩

end LocalizedBoundary
