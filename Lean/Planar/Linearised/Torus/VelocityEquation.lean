module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Momentum

/-! # Physical data for the forced periodic velocity equation

Both the initial vector field and the source are prescribed on the
physical torus. The equation uses the same two-time propagator as
the integral formula. No vorticity or Sobolev representatives are inputs.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ForceProjection (project)
open scoped ContDiff
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)}
local notation "I" => Time S
set_option maxHeartbeats 800000

theorem field_injective : Function.Injective toL2 := by
  intro u v h
  apply DFunLike.coe_injective
  apply eq_of_haar u.continuous v.continuous
  have he (i : Fin 2) : ∀ᵐ q ∂haar, component (u q) i = component (v q) i := by
    have ha := Momentum.toL2_component_ae u i
    rw [h] at ha
    filter_upwards [ha,Momentum.toL2_component_ae v i] with q hq hq'
    exact Complex.ofReal_injective (hq.symm.trans hq')
  filter_upwards [he 0,he 1] with q h0 h1
  exact Prod.ext h0 h1

namespace Operators
variable (A : Operators S Y)

/-- Smooth mean-zero solenoidal data in the physical variables.
At both endpoints the velocity derivative is taken within the slab. -/
theorem velocity_equation (v : C(Torus,Plane)) (hv : IsSmooth v)
    (hd : ∀ x, divergence (lift v) x = 0) (hm : mean (toL2 v) = 0)
    (F : ℝ → C(Torus,Plane)) (hF : SmoothPath S F) (hdF : Solenoidal S F)
    (hmF : ∀ t : I, mean (toL2 (F t)) = 0) (s : I) :
    ∃ (u : H1.State) (G : C(I,H1.State)) (k : ℝ → C(Torus,Plane)) (hk : SmoothPath S k),
      toL2 v = H1.field u ∧ (∀ t : I, toL2 (F t) = H1.field (G t)) ∧ k s = v ∧
      (∀ t : I, mean (toL2 (k t)) = 0 ∧ ∀ x, divergence (lift (k t)) x = 0) ∧
      (∀ t : I, toL2 (k t) = H1.field (H1.solution A.flow A.path u G (s,t))) ∧
      (∀ t : I, toL2 (k t) = H1.field (A.velocity.op t s u) + ∫ r in (s:ℝ)..(t:ℝ),
        H1.field (A.velocity.op t (A.flow.transport.clip r) (G (A.flow.transport.clip r)))) ∧
      ∀ t : I, HasDerivWithinAt (fun r => toL2 (k r))
        (toL2 (F t) - project (toL2 (mixedField (Y t) (k t)
          (A.path.slice t) (hk.slice t)))) (Icc 0 S) t := by
  obtain ⟨u,hu,_⟩ := state_of_smooth v hv hd hm
  obtain ⟨G,hG,_⟩ := source_of_smooth F hF (fun t => hdF _ t.property) hmF
  obtain ⟨k,hk,he,hsol,hder⟩ := A.momentum u G (smooth_curl v hv hu)
    (smooth_curl_source F hF hG) s
  refine ⟨u,G,k,hk,hu,hG,?_,hsol,he,?_,?_⟩
  · apply field_injective
    rw [he,H1.initial,hu]
  · intro t
    rw [he,H1.field_solution]
    exact A.physical_duhamel u G s t
  · intro t
    rw [hG]
    exact hder t

end Operators
end Planar.Linearised.Periodic
