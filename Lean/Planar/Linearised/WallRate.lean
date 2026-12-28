module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallSlab
public import Planar.Linearised.Velocity

/-! # The physical L² rate of change of vorticity

The scalar source and initial state can be given by their L² classes.
Smoothness is imposed only on the closed slab. The rate subtracted
from the source has both a strong Sobolev representative and the
pointwise formula of (4.4).
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 850000

def SmoothScalar (w : Scalar Ω) : Prop :=
  ∃ a : Plane → ℝ, (⇑w =ᵐ[μΩ] a) ∧ ContDiffOn ℝ ∞ a (closure Ω)

def SmoothSource (G : C(Time S,Scalar Ω)) : Prop :=
  ∃ g : ℝ → Plane → ℝ, (∀ t : I, ⇑(G t) =ᵐ[μΩ] g t) ∧
    ContDiffOn ℝ ∞ (Function.uncurry g) (Icc 0 S ×ˢ closure Ω)

theorem smooth_data (dom : Domain Ω Γ) {w : Scalar Ω} {G : C(Time S,Scalar Ω)}
    (hw : SmoothScalar w) (hG : SmoothSource G) :
    ∃ (x : Smooth) (b : ℝ → Smooth) (hb : SmoothCurve dom S b),
      w = scalar dom 0 (ofSmooth dom 0 x) ∧ G = forcing hb := by
  obtain ⟨a,ha,ha'⟩ := hw
  obtain ⟨g,hg,hg'⟩ := hG
  obtain ⟨x,hx⟩ := smooth_slice dom ha'
  obtain ⟨b,hb,he⟩ := lift_slab dom g hg'
  refine ⟨x,b,hb,Lp.ext (ha.trans ?_),?_⟩
  · filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,scalar_ae dom 0 x]
      with z hz h
    exact ((hx (subset_closure hz)).symm.trans h.symm)
  · apply ContinuousMap.ext
    intro t
    apply Lp.ext
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet,hg t,forcing_ae hb t]
      with z hz h h'
    exact h.trans ((he _ t.property z (subset_closure hz)).symm.trans h'.symm)

namespace Operators
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))

include hv in
theorem scalar_rate {w : Scalar Ω} {G : C(Time S,Scalar Ω)}
    (hw : SmoothScalar w) (hG : SmoothSource G) (s : I) :
    ∃ (f : ℝ → Smooth) (k : ℝ → Plane → Plane) (R : I → Scalar Ω),
      (∀ t : I, ⇑(A.solution w G (s,t)) =ᵐ[μΩ] (f t).val) ∧
      (∀ t : I, ∀ᵐ z ∂μΩ, curlVelocity dom (A.solution w G (s,t)) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2]) ∧
      ContDiffOn ℝ ∞ (Function.uncurry k) (Icc 0 S ×ˢ closure Ω) ∧
      (∀ t, ContDiff ℝ ∞ (k t)) ∧
      (∀ t : I, HasDerivWithinAt (fun r => A.solution w G (s,A.flow.transport.clip r))
        (G t - R t) (Icc 0 S) t) ∧
      ∀ t : I, ∀ᵐ z ∂μΩ, R t z =
        fderiv ℝ (planarCurl (V t)) z (k t z) + fderiv ℝ (f t).val z (V t z) := by
  obtain ⟨x,b,hb,rfl,rfl⟩ := smooth_data dom hw hG
  let W := fun r => A.solution (scalar dom 0 (ofSmooth dom 0 x)) (forcing hb)
    (s,A.flow.transport.clip r)
  have ho (m : ℕ) : ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar dom m (v t) = W t :=
    ⟨A.orbit hv x hb s m,A.orbit_smooth hv x hb s m,fun t _ => A.orbit_scalar hv x hb s m t⟩
  obtain ⟨f,_,ef⟩ := smooth_curve dom W ho
  obtain ⟨k,ek,hk,hc⟩ := velocity_curve dom W ho
  let R := fun t : I => (A.correction hv 2).op t (A.orbit hv x hb s 2 t) +
    A.advection hv 2 t (A.orbit hv x hb s 3 t)
  refine ⟨f,k,fun t => scalar dom 2 (R t),?_,?_,hk,hc,?_,?_⟩
  · intro t
    simpa only [W,Kernel.clip_eq] using ef t t.property
  · intro t
    simpa only [W,Kernel.clip_eq] using ek t t.property
  · intro t
    have hd := (scalar dom 2).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
      (A.orbit_derivative hv x hb s 2 t t.property)
    rw [Kernel.clip_eq,sub_sub, map_sub] at hd
    have he : scalar dom 2 (ofSmooth dom 2 (b t)) = forcing hb t := source_scalar hb 2 t
    rw [he] at hd
    exact hd.congr (fun r _ => (A.orbit_scalar hv x hb s 2 r).symm)
      (A.orbit_scalar hv x hb s 2 t).symm
  · intro t
    have eu : ∀ᵐ z ∂μΩ, curlVelocity dom (scalar dom 2 (A.orbit hv x hb s 2 t)) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2] := by
      rw [A.orbit_scalar]
      exact ek t t.property
    have ev : A.orbit hv x hb s 3 t = ofSmooth dom 3 (f t) := by
      apply scalar_injective dom 3
      rw [A.orbit_scalar]
      exact Lp.ext ((ef t t.property).trans (scalar_ae dom 3 (f t)).symm)
    have er : WallData.sample dom 2 (values dom (R t)) = scalar dom 2 (R t) :=
      (values_exists dom).choose_spec _
    dsimp only
    rw [← er]
    dsimp only [R]
    rw [map_add, A.correction_pointwise hv t _ (hc t).continuous eu,ev,
      A.advection_pointwise,map_add]
    apply (Lp.coeFn_add _ _).trans
    filter_upwards [WallData.read_ae dom (correction_continuous hv t (hc t).continuous),
      WallData.read_ae dom (advection_continuous hv t (f t))] with z h₁ h₂
    exact congrArg₂ (· + ·) h₁ h₂

end Operators
end Planar.Linearised.Wall
