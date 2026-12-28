module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallBoundsTransport
public import Planar.Linearised.WallBoundsSpace

/-! # Two-time transport on the closure of smooth Sobolev jets -/
@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open FlowAnalysis.StrongLinearEvolution (continuous_of_dense_locally_bounded continuous_uncurry)
open scoped ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (m : ℕ)
local notation "I" => Time S
set_option maxHeartbeats 600000

/-- The extensions share the same bound, even as the two times cross. -/
theorem transport_exists :
    ∃ T : Kernel S (State dom m), ∀ (t s : I) (v : Smooth),
      T.op t s (ofSmooth dom m v) = ofSmooth dom m (A.pull t s v) := by
  obtain ⟨C,hC,hb⟩ := A.pull_bound m
  choose R hR he using fun t s : I => extension dom m (A.pull t s) hC (hb t s)
  let B := fun p : I × I => R p.1 p.2
  have hc (v : Smooth) : Continuous (fun p : I × I => B p (ofSmooth dom m v)) := by
    simp only [B,he]
    exact (A.pull_continuous m v).subtype_mk _
  have hs := continuous_of_dense_locally_bounded B (ofSmooth dom m) (dense dom m)
    hc (fun p => ⟨C,Filter.Eventually.of_forall (fun q => hR q.1 q.2)⟩)
  exact ⟨⟨A.flow.time,R,continuous_uncurry B hs C (fun q => hR q.1 q.2),C,hC,hR⟩,he⟩

def spatial : Kernel S (State dom m) := (A.transport_exists m).choose

theorem spatial_smooth (t s : I) (v : Smooth) :
    (A.spatial m).op t s (ofSmooth dom m v) = ofSmooth dom m (A.pull t s v) :=
  (A.transport_exists m).choose_spec t s v

theorem spatial_laws : (A.spatial m).Transport := by
  let T := A.spatial m
  constructor
  · intro t x
    refine congrFun ((dense dom m).equalizer (T.op t t).continuous continuous_id ?_) x
    funext v
    have he : A.pull t t v = v := by
      apply Subtype.ext
      funext y
      rw [A.pull_formula,Function.comp_apply,A.flow.identity]
    exact (A.spatial_smooth m t t v).trans (congrArg (ofSmooth dom m) he)
  · intro t r s x
    refine congrFun ((dense dom m).equalizer
      ((T.op t r).continuous.comp (T.op r s).continuous) (T.op t s).continuous ?_) x
    funext v
    have he : A.pull t r (A.pull r s v) = A.pull t s v := by
      apply Subtype.ext
      funext y
      rw [A.pull_formula,A.pull_formula,A.pull_formula]
      simp only [Function.comp_apply,A.flow.compose]
    simp only [Function.comp_apply,T,A.spatial_smooth,he]

/-- The order-zero term is the physical transport of the order-zero
component for every element of the completed space. -/
theorem spatial_scalar (t s : I) (w : State dom m) :
    scalar dom m ((A.spatial m).op t s w) = A.flow.transport.op t s (scalar dom m w) := by
  refine congrFun ((dense dom m).equalizer
    ((scalar dom m).continuous.comp ((A.spatial m).op t s).continuous)
    ((A.flow.transport.op t s).continuous.comp (scalar dom m).continuous) ?_) w
  funext v
  simp only [Function.comp_apply,A.spatial_smooth]
  apply Lp.ext
  refine (scalar_ae dom m _).trans (Filter.EventuallyEq.trans ?_
    (A.flow.formula t s _).symm)
  rw [A.pull_formula]
  exact (scalar_ae dom m v).symm.comp_tendsto (A.flow.area s t).quasiMeasurePreserving.tendsto_ae

end Planar.Linearised.Wall.Operators
