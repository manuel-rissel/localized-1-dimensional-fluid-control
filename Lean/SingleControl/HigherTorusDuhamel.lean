module
public import SingleControl.HigherTorusDerivative

/-! Variation of constants with velocity forcing and no mean restriction. -/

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

theorem integrate_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : Kernel S E} (hu : T.Transport) {z g : I → E}
    (hz : Continuous z) (hg : Continuous g)
    (h : ∀ b t : I, HasDerivWithinAt (frame T b z) (T.op b t (g t)) (Icc 0 S) t)
    (s t : I) :
    z t = T.op t s (z s) + ∫ r in (s:ℝ)..(t:ℝ), T.op t (T.clip r) (g (T.clip r)) := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (frame_cont T t hz).continuousOn (f' := frame T t g) (by
      intro r hr
      have hr' : r ∈ Ioo 0 S := Ioo_subset_Ioo (le_min s.property.1 t.property.1)
        (max_le s.property.2 t.property.2) hr
      let a : I := ⟨r,Ioo_subset_Icc_self hr'⟩
      rw [frame,show T.clip r = a from projIcc_of_mem T.time a.property]
      exact ((h t a).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)).hasDerivWithinAt)
    ((frame_cont T t hg).intervalIntegrable _ _)
  simp only [frame,Kernel.clip_eq,hu.diag] at hh
  exact sub_eq_iff_eq_add'.mp hh.symm

theorem duhamel (hy : Driven F S Y) (he : EnergyLaw Y U M)
    (h : Inhomogeneous Y G S Z) (s t : I) :
    path h.sol t = U.op t s (path h.sol s) +
      ∫ r in (s:ℝ)..(t:ℝ), frame U t (path h.force) r := by
  let := phase_complete 0
  have hz : Continuous (path h.sol) := path_continuous (hz := h.sol)
    (fun r hr => (h.deriv r hr).continuousWithinAt)
  have hg : Continuous (path h.force) := path_continuous (hz := h.force) h.continuous
  exact integrate_frame (T := U) (z := path h.sol) (g := path h.force)
    he.laws hz hg (velocity_derivative hy he.agrees h) s t

end SingleControl.HigherTorus
