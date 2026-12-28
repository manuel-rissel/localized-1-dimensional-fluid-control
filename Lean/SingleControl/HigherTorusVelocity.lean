module
public import SingleControl.HigherTorusTransfer
public import SingleControl.HigherTorusSmooth
public import SingleControl.UniformPeriodicSpace

/-! Full two-time velocity propagator on the energy phase, including
both constant velocity components. -/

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

theorem linear_zero (Y : ℝ → SmoothField) (S : ℝ) :
    Linearized Y 0 S (0 : ℝ → SmoothField) := by
  refine ⟨fun _ _ => solenoidalFields.zero_mem,fun m t _ => ?_⟩
  have he : projectedMixed m (Y t) (0 : SmoothField) (smooth _) (smooth _)
      (periodic _) (periodic _) = 0 := by
    have h : projectedMixed m (Y t) ((0:ℝ) • (0:SmoothField) : SmoothField) (smooth _) (smooth _)
        (periodic _) (periodic _) =
        (0:ℝ) • projectedMixed m (Y t) (0:SmoothField) (smooth _) (smooth _) (periodic _) (periodic _) :=
      CoreTransportSobolev.projectedMixed_smul_right m _ _ (smooth _) (smooth _)
        (periodic _) (periodic _) 0
    simpa only [zero_smul] using h
  simp only [Pi.zero_apply,he,map_zero,neg_zero]
  exact hasDerivAt_const t _

def trajectories (Y : ℝ → SmoothField) (S : ℝ) : Submodule ℝ (ℝ → SmoothField) where
  carrier := {W | Linearized Y 0 S W}
  zero_mem' := linear_zero Y S
  add_mem' := fun h k => linear_add h k
  smul_mem' := fun c _ hw => linear_smul hw c

def read (Y : ℝ → SmoothField) (t : I) : trajectories Y S →ₗ[ℝ] X where
  toFun W := state (W.val t) ((show Linearized Y 0 S W.val from W.property).sol t t.property)
  map_add' _ _ := Subtype.ext ((realize 0).map_add _ _)
  map_smul' c _ := Subtype.ext ((realize 0).map_smul c _)

theorem read_continuous (W : trajectories Y S) : Continuous (fun t : I => read Y t W) := by
  have hw : Linearized Y 0 S W.val := W.property
  have hc : ContinuousOn (fun r => realize 0 (W.val r)) (Icc 0 S) :=
    fun t ht => (hw.deriv 0 t ht).continuousAt.continuousWithinAt
  exact hc.domRestrict.subtype_mk _

theorem read_dense (hy : Driven F S Y) (t : I) : DenseRange (read Y t) := by
  have hd := (denseRange_inclusion_iff (smoothStates 0).le_topologicalClosure).mpr
    fun _ h => h
  apply hd.mono
  rintro _ ⟨⟨_,v,hv,rfl⟩,rfl⟩
  obtain ⟨W,hw,he⟩ := Phases.Periodic.through hy t.property hv
  exact ⟨⟨W,hw⟩,Subtype.ext (congrArg (realize 0) he)⟩

def Agrees (Y : ℝ → SmoothField) (U : Kernel S X) : Prop :=
  ∀ W, ∀ hw : Linearized Y 0 S W, ∀ t s : I,
    U.op t s (state (W s) (hw.sol s s.property)) = state (W t) (hw.sol t t.property)

theorem read_bound (hy : Driven F S Y) (hM : Continuous M) (hm : Majorant Y S M)
    (t s : I) (W : trajectories Y S) :
    ‖read Y t W‖ ≤ factor M t s * ‖read Y s W‖ :=
  smooth_bound hy.sol hM hm W.property t s

theorem extension_read (hy : Driven F S Y) (hS : 0 ≤ S) (hM : Continuous M)
    (hn : ∀ t, 0 ≤ M t) (hm : Majorant Y S M) :
    ∃ U : Kernel S X, U.Transport ∧ (∀ t s W, U.op t s (read Y s W) = read Y t W) ∧
      ∀ t s x, ‖U.op t s x‖ ≤ factor M t s * ‖x‖ := by
  let := phase_complete 0
  refine complete_family (S := S) (D := trajectories Y S) (E := X) (R := read Y) (f := fun t s : I => factor M t s) hS ?_ ?_ ?_
    (uniform_factor hM hn) ?_
  · exact read_dense hy
  · exact read_continuous
  · exact fun _ _ => (Real.exp_pos _).le
  · exact read_bound hy hM hm

theorem extension (hy : Driven F S Y) (hS : 0 ≤ S) (hM : Continuous M)
    (hn : ∀ t, 0 ≤ M t) (hm : Majorant Y S M) :
    ∃ U : Kernel S X, U.Transport ∧ Agrees Y U ∧
      ∀ t s x, ‖U.op t s x‖ ≤ factor M t s * ‖x‖ := by
  obtain ⟨U,h₁,h₂,h₃⟩ := extension_read hy hS hM hn hm
  exact ⟨U,h₁,fun W hw t s => h₂ t s ⟨W,hw⟩,h₃⟩

end SingleControl.HigherTorus
