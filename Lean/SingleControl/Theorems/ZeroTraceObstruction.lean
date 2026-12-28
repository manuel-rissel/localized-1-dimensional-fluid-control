module
public import SingleControl.Theorems.ZeroTraceConstant
public import SingleControl.Theorems.ZeroTraceTest

/-! # Individual availability at zero forces the auxiliary trace to vanish

Insert the stationary solution in the weak equation on a unit interval.
The test constructed from the boundary datum measures the square of its
arclength norm. No sign condition on the auxiliary trace enters.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.ZeroTrace
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Reset SingleControl.Wall
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ α : ℝ → ℝ} {T M : ℝ}
    {l : VelocityInterpolation Ω M} {g : Signals c T}
    {w : V Ω T} {U : ℝ → H Ω}

open SingleControl.ClearanceBridge.Vary.Common

theorem velocity_rest (l : VelocityInterpolation Ω M) (z : X Ω) :
    ∀ᵐ t ∂time 1, velocityRHS l 1 (0 : Drive Ω 1) (0 : V Ω 1) t z = 0 := by
  have hrow : ∀ j, l.row j 0 0 = 0 := by
    intro j
    simpa using l.row_smul_left j 0 0 0
  filter_upwards [Lp.coeFn_zero (X Ω) 2 (time 1),Lp.coeFn_zero (H Ω) 2 (time 1)] with t hw hf
  rw [velocityRHS_apply,hw,hf]
  simp [convectionForm,hrow]

theorem transport_rest (B : V Ω 1 →L[ℝ] Load Ω 1) (z : X Ω) :
    ∀ᵐ t ∂time 1, B 0 t z = 0 := by
  have he : ∀ᵐ t ∂time 1, (0 : Load Ω 1) t z = 0 := by
    filter_upwards [Lp.coeFn_zero (X Ω →L[ℝ] ℝ) 2 (time 1)] with t ht
    exact congrArg (· z) ht
  exact Eq.mpr (congrArg (fun W : Load Ω 1 => ∀ᵐ t ∂time 1, W t z = 0) B.map_zero) he

theorem trace_pairing {g : Signals c 1} (hg : JointTrace c φ (fun _ => 1) g)
    (hφ : Inlet.Trace c φ) {b : BoundaryData c}
    (hb : b = (Cone.Inlet.trace_Lp hφ).toLp φ) :
    ∀ᵐ t ∂time 1, ⟪g t,b⟫_ℝ = ‖(Cone.Inlet.trace_Lp hφ).toLp φ‖^2 := by
  filter_upwards [trace_values hg hφ] with t ht
  rw [ht,one_smul,hb,real_inner_self_eq_norm_sq]

theorem add_pairing {F G H : ℝ → ℝ} {v : ℝ}
    (hf : ∀ᵐ t ∂time 1, F t = 0) (hg : ∀ᵐ t ∂time 1, G t = v)
    (hh : ∀ᵐ t ∂time 1, H t = 0) :
    (fun r => F r + 1 * G r + H r) =ᵐ[time 1] fun _ => v := by
  filter_upwards [hf,hg,hh] with t ht he hs
  rw [ht,he,hs,one_mul,zero_add,add_zero]

theorem silent_rhs (l : VelocityInterpolation Ω M) (z : X Ω)
    (B : V Ω 1 →L[ℝ] Load Ω 1) {g : Signals c 1}
    (hg : JointTrace c φ (fun _ => 1) g) (hφ : Inlet.Trace c φ)
    (hz : traceMap dom c (tangent Ω z) = (Cone.Inlet.trace_Lp hφ).toLp φ) :
    (fun r => velocityRHS l 1 (0 : Drive Ω 1) (0 : V Ω 1) r z +
      1 * ⟪g r,traceMap dom c (tangent Ω z)⟫_ℝ + B 0 r z) =ᵐ[time 1]
        fun _ => ‖(Cone.Inlet.trace_Lp hφ).toLp φ‖^2 := by
  exact add_pairing (F := fun t => velocityRHS l 1 (0 : Drive Ω 1) (0 : V Ω 1) t z)
    (G := fun t => ⟪g t,traceMap dom c (tangent Ω z)⟫_ℝ) (H := fun t => B 0 t z)
    (velocity_rest l z) (trace_pairing hg hφ hz) (transport_rest B z)

theorem constant_balance {f : ℝ → ℝ} {v : ℝ} (hf : f =ᵐ[time 1] fun _ => v)
    (he : (0:ℝ) = 0 + ∫ t in (0:ℝ)..1, f t) : v = 0 := by
  rw [interval_congr hf (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
    intervalIntegral.integral_const,sub_zero,one_smul,zero_add] at he
  exact he.symm

theorem weak_trace_zero {g : Signals c 1} (hφ : Inlet.Trace c φ)
    (hg : JointTrace c φ (fun _ => 1) g)
    {B : V Ω 1 →L[ℝ] Load Ω 1}
    (hu : ArcPath dom l 1 0 B 0 g 0 U) (he : U 1 = 0) : φ = 0 := by
  obtain ⟨z,hz⟩ := matching_test dom hφ
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine trace_injective hφ (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  refine constant_balance (silent_rhs l z B hg hφ hz) ?_
  have hi := hu.equation 1 ht z
  have hs : ⟪val Ω z,U 1⟫_ℝ = 0 := by rw [he,inner_zero_right]
  exact hs.symm.trans (hi.trans (congrArg (· + _) (inner_zero_right (𝕜 := ℝ) (val Ω z))))

theorem available_zero (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (ha : Available dom c Y 0 φ) : φ = 0 := by
  obtain ⟨_,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨g,hg⟩ := joint_trace (α := fun _ => 1) hφ continuous_const 1
  obtain ⟨v,W,hv⟩ := solve dom one_pos one_pos l (Solenoidal Ω).zero_mem (rest_drift Ω 1)
    le_rfl 0 (wallSignal_trace dom g)
  obtain ⟨he,rfl⟩ := stays_at_rest hY ha hφ hg hv
  obtain ⟨_,B,_,_,hp⟩ := hv.2
  exact weak_trace_zero (dom := dom) (l := l) (B := B) hφ hg hp
    (show W 1 = 0 from he ⟨zero_le_one,le_rfl⟩)

end SingleControl.Theorems.ZeroTrace
