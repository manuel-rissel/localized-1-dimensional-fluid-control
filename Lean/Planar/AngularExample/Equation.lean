module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Axial

/-! # Angular momentum in the controlled Navier–Stokes equation -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

variable {K ν T t : ℝ} {F : ℝ → H Ω} {v₀ W : H Ω}
  {w v : X Ω} {α : ℝ → ℝ} {dom : Domain Ω Γ}

private theorem applied {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ → E →L[ℝ] ℝ} (hd : MemLp D 2 (volume.restrict (Icc 0 T))) (v : E) :
    IntegrableOn (fun t ↦ D t v) (Icc 0 T) :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hd.integrable (by norm_num))

theorem axial_rhs (dom : Domain Ω Γ) (ho : diskAt Ω o) (l : VelocityInterpolation Ω K)
    (hW : axial dom W = 0) (u : ℝ → X Ω) (t : ℝ) (ν : ℝ) (F : ℝ → H Ω) (α : ℝ → ℝ) :
    -2 * velocityRHS l ν (load F W α) u t (angularVelocity dom) =
      axial dom (F t) + 4*ν*circulation (u t) := by
  have hm : ⟪mass.scalar dom,curl Ω (u t)⟫_ℝ = circulation (u t) := mass_identity dom _
  change (-2:ℝ) * ⟪val Ω (angularVelocity dom),W⟫_ℝ = 0 at hW
  have hw := (mul_eq_zero.mp hW).resolve_left (by norm_num)
  rw [velocityRHS_apply,axial_convection dom ho,axial_curl dom,real_inner_smul_left,
    hm,load,inner_add_right,real_inner_smul_right,hw]
  change _ = (-2:ℝ) * ⟪val Ω (angularVelocity dom),F t⟫_ℝ + _
  ring

/-- The last equation of Example 6.3 for the energy formulation (A.5).
No smoothness or zero-circulation assumption is placed on the evolving
velocity. The scalar control drops out because the profile has zero moment. -/
theorem moment_equation (dom : Domain Ω Γ) (ho : diskAt Ω o)
    (s : EnergyVelocity Ω ν T v₀ (load F W α)) (hW : axial dom W = 0)
    (hf : MemLp (load F W α) 2 (volume.restrict (Icc 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt (fun r => axial dom (s.U r))
      (axial dom (F t) + 4*ν*circulation (s.w t)) t := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  by_cases hT : 0 < T
  · let g (r : ℝ) := velocityRHS l ν (load F W α) s.w r (angularVelocity dom)
    have hi : IntervalIntegrable g volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (applied (E := X Ω) (s.dual l hf) (angularVelocity dom))
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t hd ht
    have h := ((hd (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self ht)
      0 left_mem_uIcc).const_add ⟪val Ω (angularVelocity dom),v₀⟫_ℝ).const_mul (-2:ℝ)
    rw [← axial_rhs dom ho l hW]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact congrArg ((-2:ℝ) * ·) (s.equation l r (Ioo_subset_Icc_self hr) (angularVelocity dom))
  · simp [Ioo_eq_empty hT]

/-- The observation in (2.3) is the angular moment applied to the terminal velocity.
This applies to targets of arbitrary circulation. -/
theorem axial_control (dom : Domain Ω Γ) (hw : Observes W)
    {Δ ε : ℝ} (hν : 0 < ν) (hd : 0 < Δ) (ht : Δ < T) (hx : v₀ ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (v : X Ω) (hε : 0 < ε) :
    ∃ α, Control T Δ α ∧
      ∃ s : InteriorFlow Ω ν T (load F W α), s.U 0 = v₀ ∧
      ∃ y : X Ω, s.U T = val Ω y ∧ ‖y-v‖ < ε ∧
        axial dom (s.U T) = axial dom (val Ω v) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L := ((axial dom).comp (val Ω)).smulRight e
  obtain ⟨α,ha,s,hs,y,hy,hε',he⟩ := hw ν T Δ hν hd ht v₀ hx F hf 1 L v ε hε
  refine ⟨α,ha,s,hs,y,hy,hε',?_⟩
  rw [hy]
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) he
  simpa [L,e] using h

end Planar.Interior.AngularExample
