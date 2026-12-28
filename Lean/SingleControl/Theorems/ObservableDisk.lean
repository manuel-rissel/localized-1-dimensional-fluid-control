module
public import SingleControl.Theorems.ObservableSmooth

/-! # Differential of angular momentum and kinetic energy on a disk -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Observable

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior (diskAt)
open Planar.Interior.AngularExample
open scoped ContDiff InnerProductSpace

variable {Ω Γ : Set Plane}

/-- R is an element of the actual divergence-free tangent H¹ space. -/
theorem rotation_value (dom : Domain Ω Γ) (ho : diskAt Ω 0) :
    ⇑(val Ω (angularVelocity dom)) =ᵐ[volume.restrict Ω]
      (fun x => vectorEquiv (-x.2,x.1)) := by
  refine (axial_value dom ho).trans (Eventually.of_forall ?_)
  intro x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [axisField, vectorEquiv_apply, vector]

theorem rotation_ne_zero (dom : Domain Ω Γ) : angularVelocity dom ≠ 0 := by
  intro he
  have h := (axial_curl dom).symm
  rw [he, map_zero] at h
  have hm : mass.scalar dom = 0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h1 := mass.coe_scalar dom
  rw [hm] at h1
  obtain ⟨x,_,hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (dom.isOpen.measure_pos volume dom.nonempty).ne'
    ((Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm.trans h1)
  simp [mass_eq] at hx

theorem momentum_pair (dom : Domain Ω Γ) (ho : diskAt Ω 0) (u : X Ω) :
    momentum Ω u = ⟪val Ω (angularVelocity dom), val Ω u⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [axial_value dom ho] with x hx
  rw [hx,axis_inner]

theorem kinetic_norm (u : X Ω) : kinetic Ω u = 1 / 2 * ‖val Ω u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [kinetic, real_inner_self_eq_norm_sq]

theorem momentum_derivative (dom : Domain Ω Γ) (ho : diskAt Ω 0) (v : X Ω) :
    HasFDerivAt (momentum Ω) ((innerSL ℝ (val Ω (angularVelocity dom))).comp (val Ω)) v := by
  have he : (momentum Ω : X Ω → ℝ) =
      ⇑((innerSL ℝ (val Ω (angularVelocity dom))).comp (val Ω)) :=
    funext (momentum_pair dom ho)
  rw [he]
  exact ContinuousLinearMap.hasFDerivAt _

theorem kinetic_derivative (v : X Ω) :
    HasFDerivAt (kinetic Ω) ((innerSL ℝ (val Ω v)).comp (val Ω)) v := by
  rw [show (kinetic Ω : X Ω → ℝ) = (fun u => 1 / 2 * ‖val Ω u‖ ^ 2)
    from funext kinetic_norm]
  have h := ((val Ω).hasFDerivAt (x := v)).norm_sq.const_mul (1 / 2)
  rw [two_smul,smul_add,← add_smul,show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,one_smul] at h
  exact h

def joint (u : X Ω) : Vec := vectorEquiv (momentum Ω u, kinetic Ω u)

theorem joint_smooth (hΩ : Bornology.IsBounded Ω) :
    ContDiff ℝ ∞ (joint : X Ω → Vec) :=
  vectorEquiv.contDiff.comp ((momentum_smooth hΩ (Subset.refl Ω)).prodMk
    (kinetic_smooth (Subset.refl Ω)))

theorem joint_derivative (dom : Domain Ω Γ) (ho : diskAt Ω 0) (v w : X Ω) :
    fderiv ℝ joint v w = vectorEquiv
      (⟪val Ω (angularVelocity dom), val Ω w⟫_ℝ, ⟪val Ω v, val Ω w⟫_ℝ) := by
  have h := vectorEquiv.hasFDerivAt.comp v
    ((momentum_derivative dom ho v).prodMk (kinetic_derivative v))
  exact congrArg (fun A : X Ω →L[ℝ] Vec => A w) h.fderiv

theorem joint_eq_iff (u v : X Ω) :
    joint u = joint v ↔ momentum Ω u = momentum Ω v ∧ kinetic Ω u = kinetic Ω v := by
  simp only [joint, vectorEquiv.injective.eq_iff, Prod.mk.injEq]

theorem rigid_iff (dom : Domain Ω Γ) (ho : diskAt Ω 0) (v : X Ω) (c : ℝ) :
    v = c • angularVelocity dom ↔
      ⇑(val Ω v) =ᵐ[volume.restrict Ω] (fun x => c • vectorEquiv (-x.2,x.1)) := by
  have he : ⇑(val Ω (c • angularVelocity dom)) =ᵐ[volume.restrict Ω]
      (fun x => c • vectorEquiv (-x.2,x.1)) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (val Ω (angularVelocity dom)), rotation_value dom ho]
      with x hx hy
    rw [hx, Pi.smul_apply, hy]
  exact ⟨fun h => h.symm ▸ he, fun h => val_injective dom.isOpen (Lp.ext (h.trans he.symm))⟩

/-- At a rigid target, exact matching already determines the terminal state,
including when the target velocity is zero. -/
theorem rigid_unique (dom : Domain Ω Γ) (ho : diskAt Ω 0) {u v : X Ω} {c : ℝ}
    (hv : v = c • angularVelocity dom)
    (hm : momentum Ω u = momentum Ω v) (hk : kinetic Ω u = kinetic Ω v) : u = v := by
  rw [momentum_pair dom ho, momentum_pair dom ho] at hm
  rw [kinetic_norm, kinetic_norm] at hk
  have he : ⟪val Ω u, val Ω v⟫_ℝ = ‖val Ω v‖ ^ 2 := by
    rw [real_inner_comm, ← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [hv, map_smul]
    conv_rhs => lhs; rw [hv, map_smul]
    rw [real_inner_smul_left, real_inner_smul_left, hm]
  apply val_injective dom.isOpen
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h0 : ‖val Ω u - val Ω v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, he]
    linarith
  exact sq_eq_zero_iff.mp h0

end SingleControl.Theorems.Observable
