module
public import SingleControl.ConeTraceEquation
public import Boundary.SmoothBackground

/-! # Uniqueness on the full physical test space and the normal derivative -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 480000

variable {Ω Γ : Set Plane} {K ν T M : ℝ} {l : VelocityInterpolation Ω K}
  {x y : H Ω} {w v : V Ω T} {F G : Load Ω T} {U W : ℝ → H Ω}
  {B : V Ω T →L[ℝ] Load Ω T}

open Planar.ArcControl
variable {c : Arcs Ω Γ} {h : Domain Ω Γ} {f : Lp (H Ω) 2 (time T)} {g : Signals c T}

/-- It suffices to check a closed condition on smooth rotated gradients
of Dirichlet potentials. The proof uses the continuous curl inverse. -/
theorem stream_induction (h : Domain Ω Γ) {P : X Ω → Prop}
    (hc : IsClosed {z | P z})
    (hs : ∀ (z : X Ω) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ →
      (∀ y ∈ frontier Ω, ψ y = 0) →
      ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ → P z)
    (z : X Ω) : P z := by
  have hd := dense_reconstruction h.curl_bijective (TestSpace Ω) (testSpace_dense h.isOpen)
  refine closure_minimal ?_ hc (hd z)
  rintro _ ⟨u,rfl⟩
  obtain ⟨q,hq,_,_,he⟩ := (mem_testSpace_iff u.val).mp u.property
  obtain ⟨ψ,hψ,h₀,_,hv⟩ := h.smooth_stream hq he.symm
  exact hs _ ψ hψ h₀ hv

def normalDerivative (c : Arcs Ω Γ) (ψ : Plane → ℝ) (y : ℝ) :=
  ⟪gradient ψ (c.ξ y),c.n y⟫_ℝ

theorem tau_turned (c : Arcs Ω Γ) (ψ : Plane → ℝ) :
    tau c (turn ∘ gradient ψ) = normalDerivative c ψ := by
  funext y
  simp [tau,normalDerivative,PiLp.inner_apply,Fin.sum_univ_two,add_comm]

theorem trace_normal (h : Domain Ω Γ) (c : Arcs Ω Γ) (z : X Ω)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hz : ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ) :
    ⇑(traceMap h c (tangent Ω z)) =ᵐ[Inlet.ds c] normalDerivative c ψ := by
  rw [← tau_turned]
  exact (tangent_trace h c).choose_spec _ _ (turn.contDiff.comp (smooth_gradient hψ)) hz

/-- The wall trace in the velocity equation is canonical. Agreement
with the normal derivative on the smooth Dirichlet stream fields
already determines the map on the entire test space. -/
theorem trace_unique (h : Domain Ω Γ) (c : Arcs Ω Γ)
    (A : X Ω →L[ℝ] BoundaryData c)
    (ha : ∀ (z : X Ω) (ψ : Plane → ℝ), ContDiff ℝ ∞ ψ →
      (∀ y ∈ frontier Ω, ψ y = 0) →
      ⇑(val Ω z) =ᵐ[volume.restrict Ω] turn ∘ gradient ψ →
      ⇑(A z) =ᵐ[Inlet.ds c] normalDerivative c ψ) :
    A = (traceMap h c).comp (tangent Ω) := by
  refine ContinuousLinearMap.ext (stream_induction h
    (isClosed_eq A.continuous ((traceMap h c).continuous.comp (tangent Ω).continuous)) ?_)
  intro z ψ hψ h₀ hz
  exact Lp.ext ((ha z ψ hψ h₀ hz).trans (trace_normal h c z hψ hz).symm)
end SingleControl.Cone.Rough
