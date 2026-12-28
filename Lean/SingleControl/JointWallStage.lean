module
public import SingleControl.JointWallReset
public import SingleControl.JointWallInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joining one common reset to one target-dependent injection -/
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


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.Approximation
variable {W : Set (TestSpace Ω)}


def drive (P : Set (Data Ω T)) : C(P,Drive Ω T) :=
  ⟨fun p => p.val.2,continuous_subtype_val.snd⟩

def drivePair (P : Set (Data Ω T)) (K : Type) [TopologicalSpace K] : C(P × K,Drive Ω T) :=
  ⟨fun i => i.1.val.2,continuous_fst.subtype_val.snd⟩

theorem Injectable.stage (h : Injectable dom c Y φ ψ) (hc : IsCompact P) (hw : IsCompact W)
    (hη : 0 < η) (u : TestPlan dom ψ P W b η ε) (X : C(P,Scalar Ω)) :
    ∃ B, Family W u.run.b (u.run.b-u.run.r^2) η B ∧
      ∃ Z : C(P × W,Scalar Ω), ∀ (p : P) (y : W),
        Acts dom c Y φ (u.run.b-u.run.r^2) u.run.b p.val.2 (B y)
          (recover dom (X p)) (Z (p,y)) ∧
        ∀ z, u.run.wall p.val (u.lift y) (X p) z →
          ‖Z (p,y)-z (u.run.r^2)‖ ≤ u.run.aux.θ := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hc
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  have ha := u.run.aux.pre.start.trans u.run.aux.pre.interval
  have hd := pow_pos u.run.aux.radius 2
  have ht : u.run.b-u.run.r^2 + u.run.r^2 ≤ T := by
    rw [sub_add_cancel]
    exact u.run.aux.stop
  obtain ⟨J,hJ,hj,hs⟩ := u.run.aux.support
  have hjoint (n : ℕ) : Continuous (fun i : W × ℝ =>
      iteratedDeriv n (u.run.aux.α (u.lift i.1)) i.2) := (u.run.aux.joint n).comp
    ((u.lift.continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨B,hB,Z,hZ⟩ := h T _ _ η _ ha hd ht hη u.run.aux.tolerance P W X (drive P)
    (fun y => u.run.aux.α (u.lift y)) (fun y => u.run.aux.smooth _)
    ⟨J,hJ,hj,fun _ => hs _⟩ hjoint
  rw [sub_add_cancel] at hB hZ
  refine ⟨B,hB,Z,fun p y => ⟨(hZ p y).1,?_⟩⟩
  rintro z ⟨G,hg⟩
  exact ((hZ p y).2 z G hg).le

end SingleControl.JointWall
