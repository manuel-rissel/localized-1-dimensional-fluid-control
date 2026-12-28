module
public import SingleControl.JointWallViscosity

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical endpoint control from local trace and transport realization -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


open scoped InnerProductSpace
variable {ν : ℝ} {A : K → ℝ → ℝ}


variable {P : Set (Data Ω T)} {D : Set (H Ω × (ℝ → H Ω))}


theorem LocalTraces.testControl (h : LocalTraces dom c Y φ) (hm : Elementary dom c Y φ)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hne : ∃ z, φ z ≠ 0) :
    TestControl dom m φ := by
  intro ν T b η hν hb hbt hη x hx F hf
  have hf' : MemLp F 2 (time T) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hf
  let p : Data Ω T := (⟨x,hx⟩,hf'.toLp _)
  refine h.viscosity hm hY hφ hne hν hb hbt
    (isCompact_singleton (x := p)) ?_ hη
  rintro _ rfl
  exact ⟨p,mem_singleton _,rfl,hf'.coeFn_toLp⟩

theorem Words.testControl {u : Cut.OutwardLift m Y} {E W : Set Plane}
    {hu : IsOpen W} {hd : Disjoint W (frontier Ω ∩ E)} (h : Words dom u φ E W hu hd)
    (ho : IsOpen E) (hne : (frontier Ω ∩ E).Nonempty)
    (hi : Ω ⊆ W) (hs : ∀ L : ℝ, 0 < L → Cut.initial u.flow (closure Ω) L ⊆ W)
    (hC : ConeRealization dom m Y φ) (hcut : Cut.realizes u dom)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hn : ∃ y, φ y ≠ 0)
    (hl : LocalTraces dom c Y φ) : TestControl dom m φ :=
  hl.testControl (h.elementary ho hne hi hs hC hcut hY hφ) hY hφ hn

/-- The geometry, profile and both realization requirements precede
all viscosity, data, observation, target and accuracy quantifiers. -/
theorem boundary_of_local
    (h : ∀ Ω Γ : Set Plane, ∀ dom : Domain Ω Γ, ∀ c : Arcs Ω Γ, ∀ m : Densities c,
      ∀ Y : H Ω, ProfileLift m Y → LocalTraces dom c Y m.u ∧ Elementary dom c Y m.u) :
    Wall.BoundaryStatement := by
  intro Ω Γ dom c m
  obtain ⟨Y,hY⟩ := harmonic_lift dom m
  obtain ⟨hl,hm⟩ := h Ω Γ dom c m Y hY
  obtain ⟨y,hy,hy'⟩ := exists_between c.pos
  exact (hl.testControl hm hY (Inlet.inlet_trace m) ⟨y,(m.in_pos y ⟨hy,hy'⟩).ne'⟩).controls

end SingleControl.JointWall
