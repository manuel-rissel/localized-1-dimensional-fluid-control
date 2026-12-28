module
public import SingleControl.Theorems.ObservableDisk

/-! # Rank of the joint angular momentum and energy observation -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Observable

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior (diskAt)
open Planar.Interior.AngularExample (angularVelocity)
open scoped InnerProductSpace

variable {Ω Γ : Set Plane}

private theorem solve_rows (hΩ : IsOpen Ω) {r v : X Ω} (hr : r ≠ 0)
    (hv : ∀ c : ℝ, v ≠ c • r) (a b : ℝ) :
    ∃ w : X Ω, ⟪val Ω r, val Ω w⟫_ℝ = a ∧ ⟪val Ω v, val Ω w⟫_ℝ = b := by
  let A := val Ω r
  let B := val Ω v
  have ha : ⟪A,A⟫_ℝ ≠ 0 :=
    (real_inner_self_pos.mpr ((map_ne_zero_iff (val Ω) (val_injective hΩ)).mpr hr)).ne'
  let c := ⟪A,B⟫_ℝ / ⟪A,A⟫_ℝ
  let q := v - c • r
  have hq : q ≠ 0 := sub_ne_zero.mpr (hv c)
  have he : val Ω q = B - c • A := by rw [show q = v - c • r from rfl, map_sub, map_smul]
  have h0 : ⟪A, val Ω q⟫_ℝ = 0 := by
    rw [he, inner_sub_right, real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha).symm
  have hb : ⟪B, val Ω q⟫_ℝ ≠ 0 := by
    have hp : ⟪val Ω q, val Ω q⟫_ℝ ≠ 0 :=
      (real_inner_self_pos.mpr ((map_ne_zero_iff (val Ω) (val_injective hΩ)).mpr hq)).ne'
    conv_lhs at hp => lhs; rw [he]
    rwa [inner_sub_left, real_inner_smul_left, h0, mul_zero, sub_zero] at hp
  let s := a / ⟪A,A⟫_ℝ
  let t := (b - s * ⟪B,A⟫_ℝ) / ⟪B,val Ω q⟫_ℝ
  refine ⟨s • r + t • q, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, h0, mul_zero, add_zero]
    exact div_mul_cancel₀ _ ha
  · rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, show t * ⟪B,val Ω q⟫_ℝ = _ from div_mul_cancel₀ _ hb]
    exact add_sub_cancel _ _

/-- A two-dimensional right inverse exists exactly away from rigid rotations. -/
theorem joint_onto_iff (dom : Domain Ω Γ) (ho : diskAt Ω 0) (v : X Ω) :
    Function.Surjective (fderiv ℝ joint v) ↔ ∀ c : ℝ, v ≠ c • angularVelocity dom := by
  constructor
  · intro hs c he
    obtain ⟨w, hw⟩ := hs (vectorEquiv (0, 1))
    rw [joint_derivative dom ho, vectorEquiv.injective.eq_iff, Prod.mk.injEq] at hw
    have hb := hw.2
    rw [he, map_smul, real_inner_smul_left, hw.1, mul_zero] at hb
    exact zero_ne_one hb
  · intro hv y
    obtain ⟨⟨a,b⟩,rfl⟩ := vectorEquiv.surjective y
    obtain ⟨w,ha,hb⟩ := solve_rows dom.isOpen (rotation_ne_zero dom) hv a b
    refine ⟨w, ?_⟩
    rw [joint_derivative dom ho, ha, hb]

end SingleControl.Theorems.Observable
