module
public import SingleControl.MeshRegularRead
public import SingleControl.MeshSignalPair
public import SingleControl.SignedPassiveBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Physical clock for equally spaced impulses -/
@[expose] public noncomputable section
namespace SingleControl.Clock
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open scoped ContDiff
set_option maxHeartbeats 700000

variable {T a b h ρ R s t x κ γ : ℝ} {n : ℕ} {i j : Fin n}
  {σ : Fin n → Pulse.Slot} {f χ : ℝ → ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ} {I : Set ℝ}

def silent (e : ℝ) (hr : 0 < ρ) : Pulse.Slot where
  shape := 0
  valid := ⟨contDiff_const,by simp,by simp [primitive]⟩
  A := 0
  r := ρ
  pos := hr
  stop := e

def grid (n : ℕ) (a h : ℝ) (hr : 0 < ρ) (i : Fin n) :=
  silent (a+h*i.val+h/2) hr

structure Timing (T a b h ρ : ℝ) (σ : Fin n → Pulse.Slot) : Prop where
  start : 0 < a
  finish : b < T
  width : n*h = b-a
  step : 0 < h
  small : 16*ρ^2 < h
  center : ∀ i, (σ i).stop = a+h*i.val+h/2
  radius : ∀ i, (σ i).r = ρ
  cost : ∀ i, (σ i).bound = 0

theorem timing (ha : 0 < a) (hb : b < T) (hw : n*h = b-a) (hh : 0 < h)
    (hr : 0 < ρ) (hs : 16*ρ^2 < h) : Timing T a b h ρ (grid n a h hr) :=
  ⟨ha,hb,hw,hh,hs,fun _ => rfl,fun _ => rfl,fun _ => by simp [grid,silent,Slot.bound]⟩

end SingleControl.Clock
