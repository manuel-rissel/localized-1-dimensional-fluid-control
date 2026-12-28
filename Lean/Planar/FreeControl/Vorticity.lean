module

public import Planar.FreeControl.Trace

/-! # The original vorticity equation with both traces -/

@[expose] public noncomputable section
namespace Planar.FreeControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {ν T Δ s b t d : ℝ} {F G : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "μΩ" => volume.restrict Ω
variable {z y : ℝ → Scalar Ω} {W V A B : ℝ → H Ω} {f a : ℝ → ℝ}
  {z₀ y₀ : Scalar Ω} {M R K C : ℝ}
variable {L P : ℝ → Scalar Ω →L[ℝ] H Ω}

namespace Fields
variable {d : Fields Ω}

/-- Weak vorticity formulation (3.2), (3.4). The trace is imposed
by subtracting its extension in the Dirichlet graph. The transport
flux is the pointwise product of the total velocity and vorticity. -/
structure Solves (d : Fields Ω) (dom : Domain Ω Γ) (ν T : ℝ) (F : ℝ → H Ω)
    (z₀ : Scalar Ω) (z : ℝ → Scalar Ω) (W : ℝ → H Ω) : Prop where
  initial : z 0 = z₀
  continuous : ContinuousOn z (Icc 0 T)
  dissipation : MemLp W 2 (volume.restrict (Icc (0:ℝ) T))
  trace : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
    DirichletGraph (z t - d.g t) (W t - d.grad t)
  transport : ∃ B : ℝ → H Ω,
    (∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), ∀ᵐ x ∂volume.restrict Ω,
      B t x = z t x • (d.velocity dom z t).val 0 x) ∧
    MemLp (fun r => B r - ν • W r + turnField Ω (F r)) 2 (volume.restrict (Icc (0:ℝ) T)) ∧
    WeakFlux T z (fun r => B r - ν • W r + turnField Ω (F r))

def transport (d : Fields Ω) (dom : Domain Ω Γ) (z : ℝ → Scalar Ω) (t : ℝ) : H Ω :=
  advect (reconstruction dom.curl_bijective (z t-d.g t)) (z t-d.g t) +
    d.D t (z t) + d.M t (curlVelocity dom (z t-d.g t))

theorem split_velocity (d : Fields Ω) (dom : Domain Ω Γ) (z : ℝ → Scalar Ω) (t : ℝ) :
    (d.velocity dom z t).val 0 =
      (d.velocity dom d.g t).val 0 + curlVelocity dom (z t-d.g t) := by
  change (d.U t).val 0 + curlVelocity dom (z t) =
    (d.U t).val 0 + curlVelocity dom (d.g t) + curlVelocity dom (z t-d.g t)
  rw [map_sub]
  abel

theorem Valid.product (h : Valid dom d T) (ht : t ∈ Icc 0 T)
    {g : H Ω} (hz : DirichletGraph (z t - d.g t) g) :
    ∀ᵐ x ∂μΩ, d.transport dom z t x = z t x • (d.velocity dom z t).val 0 x := by
  let v := reconstruction dom.curl_bijective (z t-d.g t)
  let u := curlVelocity dom (z t-d.g t)
  let r := z t - d.g t
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  rw [split_velocity]
  filter_upwards [Lp.coeFn_add (advect v r + d.D t (z t)) (d.M t u),
    Lp.coeFn_add (advect v r) (d.D t (z t)),h.drift_ae t ht (z t),h.mult_ae t ht u,
    advect_ae l v hz,Lp.coeFn_sub (z t) (d.g t),Lp.coeFn_add ((d.velocity dom d.g t).val 0) u]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change (advect v r + d.D t (z t) + d.M t u : H Ω) x = _
  have h₈ : advect v r x = r x • u x := h₅
  have h₉ : r x = z t x - d.g t x := h₆
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,h₈,h₉,h₇,Pi.add_apply,smul_add,sub_smul]
  abel

theorem split_flux (d : Fields Ω) (dom : Domain Ω Γ) (ν : ℝ) (F W : ℝ → H Ω)
    (z : ℝ → Scalar Ω) :
    (fun t => d.transport dom z t - ν • W t + turnField Ω (F t)) =
      reducedFlux dom ν (d.operator dom) (d.load ν F) (z-d.g) (W-d.grad) + d.dt := by
  funext t
  simp only [Pi.add_apply,Pi.sub_apply,reducedFlux,transport,operator,load,offset,
    add_apply,ContinuousLinearMap.comp_apply,smul_sub]
  rw [map_sub (d.D t)]
  abel

end Fields

end Planar.FreeControl
