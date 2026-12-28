module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBoundsLift
public import Planar.Linearised.WallClassical

/-! # Classical wall solutions from closed-domain data

Time and space extensions of the initial vorticity and the forcing
are internal to the proof. The data used in (A.17) are their actual
restrictions in L². At a boundary point the spatial derivatives are
those of smooth representatives agreeing throughout the fluid.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators

open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.GlobalVectorCalculus (planarCurl)
open scoped ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S)
local notation "I" => Time S
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 700000

theorem slab_solution (hv : ContDiff ℝ ∞ (Function.uncurry V))
    (a : Plane → ℝ) (ha : ContDiffOn ℝ ∞ a (closure Ω))
    (g : ℝ → Plane → ℝ) (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc 0 S ×ˢ closure Ω))
    (s : I) :
    ∃ (w : Scalar Ω) (G : C(I,Scalar Ω)) (f : ℝ → Smooth) (k : ℝ → Plane → Plane),
      (⇑w =ᵐ[μΩ] a) ∧ (∀ t : I, ⇑(G t) =ᵐ[μΩ] g t) ∧
      (∀ t : I, ⇑(A.solution w G (s,t)) =ᵐ[μΩ] (f t).val) ∧
      SmoothCurve dom S f ∧
      ContDiffOn ℝ ∞ (curveValue f) (Icc 0 S ×ˢ closure Ω) ∧
      (∀ t : I, ∀ᵐ z ∂μΩ, curlVelocity dom (A.solution w G (s,t)) z =
        WithLp.toLp 2 ![(k t z).1,(k t z).2]) ∧
      ContDiffOn ℝ ∞ (Function.uncurry k) (Icc 0 S ×ˢ closure Ω) ∧
      EqOn (f s).val a (closure Ω) ∧
      ∀ t : I, ∀ z ∈ closure Ω, HasDerivWithinAt (fun r => (f r).val z)
        (g t z - fderiv ℝ (planarCurl (V t)) z (k t z) -
          fderiv ℝ (f t).val z (V t z)) (Icc 0 S) t := by
  obtain ⟨x,hx⟩ := smooth_slice dom ha
  obtain ⟨b,hb,he⟩ := lift_slab dom g hg
  obtain ⟨f,k,hw,hf,hj,hk,hk',hi,hd⟩ := A.classical_solution hv x hb s
  refine ⟨scalar dom 0 (ofSmooth dom 0 x),forcing hb,f,k,?_,?_,hw,hf,hj,hk,hk',
    hi.trans hx,?_⟩
  · apply (scalar_ae dom 0 x).trans
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with z hz
    exact hx (subset_closure hz)
  · intro t
    apply (forcing_ae hb t).trans
    filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with z hz
    exact he _ t.property z (subset_closure hz)
  · intro t z hz
    rw [← he _ t.property z hz]
    exact hd t z hz

end Planar.Linearised.Wall.Operators
