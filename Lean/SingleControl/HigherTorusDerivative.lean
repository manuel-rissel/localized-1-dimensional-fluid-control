module
public import SingleControl.HigherTorusLaw

/-! A time derivative formula for the transported, forced velocity. -/

@[expose] public noncomputable section
namespace SingleControl.HigherTorus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic realize_injective)
open PhysicalPhaseSpace (solenoidalFields smoothStates)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open CoreTransportSobolev (projectedMixed)
open SingleControl.Energy.Torus
open CanonicalLinearizedProjection (Family)
open Planar.Linearised
open scoped Topology ContDiff InnerProductSpace Interval
attribute [local irreducible] TorusSobolev.HasOrder
variable {F : Family} {Y Z W : ℝ → SmoothField} {v : SmoothField}
  {S a b t : ℝ} {M : ℝ → ℝ}
local notation "I" => Time S

open ForcedEvolution (phase phase_complete)
open UniformPeriodic (X state view)

open SingleControl.HigherEuler (frame frame_cont)
variable {U : Kernel S X} {G : ℝ → SmoothField}

structure Inhomogeneous (Y G : ℝ → SmoothField) (S : ℝ) (Z : ℝ → SmoothField) : Prop where
  sol : ∀ t ∈ Icc 0 S, Z t ∈ solenoidalFields
  force : ∀ t ∈ Icc 0 S, G t ∈ solenoidalFields
  continuous : ContinuousOn (fun t => realize 0 (G t)) (Icc 0 S)
  deriv : ∀ t ∈ Icc 0 S, HasDerivWithinAt (fun r => realize 0 (Z r))
    (realize 0 (G t) - projectedMixed 0 (Y t) (Z t)
      (smooth _) (smooth _) (periodic _) (periodic _)) (Icc 0 S) t

def path (hz : ∀ t ∈ Icc 0 S, Z t ∈ solenoidalFields) (r : I) : X :=
  state (Z r) (hz r r.property)

theorem path_continuous {hz : ∀ t ∈ Icc 0 S, Z t ∈ solenoidalFields}
    (h : ContinuousOn (fun t => realize 0 (Z t)) (Icc 0 S)) : Continuous (path hz) :=
  (h.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _

theorem difference_derivative (h : Inhomogeneous Y G S Z) (hw : Linearized Y 0 S W)
    (U : Kernel S X) (t : I) (ht : W t = Z t) :
    HasDerivWithinAt (fun r => path h.sol (U.clip r) - path hw.sol (U.clip r))
      (path h.force t) (Icc 0 S) t := by
  have hd := hw.deriv 0 t t.property
  rw [ht] at hd
  have he := (h.deriv t t.property).sub hd.hasDerivWithinAt
  rw [sub_neg_eq_add,sub_add_cancel] at he
  have hi : HasDerivWithinAt
      (fun r => realize 0 (Z (U.clip r)) - realize 0 (W (U.clip r)))
        (realize 0 (G t)) (Icc 0 S) t := by
    refine he.congr ?_ ?_
    · intro r hr
      rw [show (U.clip r : ℝ) = r from congrArg Subtype.val (projIcc_of_mem U.time hr)]
      rfl
    · rw [U.clip_eq]
      rfl
  rw [hasDerivWithinAt_iff_tendsto_slope] at hi ⊢
  apply tendsto_subtype_rng.mpr
  simp only [slope_def_module] at hi ⊢
  exact hi

theorem derivative_against_free {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Kernel S E) (b t : I) {φ ψ : I → E} {v : E}
    (h : HasDerivWithinAt (fun r => φ (U.clip r) - ψ (U.clip r)) v (Icc 0 S) t)
    (ht : φ t = ψ t) (hc : ∀ r : I, U.op b r (ψ r) = ψ b) :
    HasDerivWithinAt (frame U b φ) (U.op b t v) (Icc 0 S) t := by
  have hf : HasDerivWithinAt (fun r => U.op b (U.clip r) ((φ - ψ) t))
      (U.op b t 0) (Icc 0 S) t := by
    simp only [Pi.sub_apply,ht,sub_self,map_zero]
    exact hasDerivWithinAt_const _ _ _
  have hd := frame_derivative U b t (φ := φ - ψ) h hf
  unfold frame at hd ⊢
  simpa only [Pi.sub_apply,map_sub,hc,add_zero,sub_add_cancel] using hd.add_const (ψ b)

theorem velocity_derivative (hy : Driven F S Y) (he : Agrees Y U)
    (h : Inhomogeneous Y G S Z) (b t : I) :
    HasDerivWithinAt (frame U b (path h.sol)) (U.op b t (path h.force t)) (Icc 0 S) t := by
  obtain ⟨W,hw,ht⟩ := Phases.Periodic.through hy t.property (h.sol t t.property)
  exact derivative_against_free U b t (ψ := path hw.sol) (difference_derivative h hw U t ht)
    (Subtype.ext (congrArg (realize 0) ht.symm)) (he W hw b)

end SingleControl.HigherTorus
