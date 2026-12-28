module
public import SingleControl.JointWallPrefix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common single-amplitude reset acting on compact data -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 180000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


theorem Elementary.prepare (h : Elementary dom c Y φ) (hc : IsCompact P) (hη : 0 < η)
    (u : Preparation dom a b ε P) :
    ∃ α, Admissible b a η α ∧ ∃ Z : C(P,Scalar Ω), ∀ p,
      Acts dom c Y φ 0 b p.val.2 α p.val.1 (Z p) ∧ u.ends p.val (Z p) := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hc
  let D : C(P,Data Ω b) := ⟨fun p => (p.val.1,initialDrive u.stop p.val.2),
    (initialData_continuous u.stop).comp continuous_subtype_val⟩
  have hn := Nat.cast_pos (α := ℝ) |>.mpr u.positive
  have ht : a+(u.count:ℝ)*((b-a)/u.count) = b := by
    rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel]
  obtain ⟨α,hα,Z,hZ⟩ := h.on_grid u.start (div_pos (sub_pos.mpr u.interval) hn)
    ht hη u.width.1 u.J u.choices D
  exact ⟨α,hα,Z,fun p => initial_acts_full u p.val (D p) rfl (hZ p)⟩

theorem Elementary.reset (h : Elementary dom c Y φ) (ha : 0 < a) (hab : a < b)
    (ht : b ≤ T) (hc : IsCompact P) (hη : 0 < η) (he : 0 < ε) :
    ∃ α, Admissible b a η α ∧ ∃ Z : C(P,Scalar Ω), ∀ p,
      Acts dom c Y φ 0 b p.val.2 α p.val.1 (Z p) ∧ ‖Z p‖ < ε := by
  obtain ⟨u⟩ := Injection.prepare dom ha hab ht hc he
  obtain ⟨α,hα,Z,hZ⟩ := h.prepare hc hη u
  exact ⟨α,hα,Z,fun p => ⟨(hZ p).1,u.small p.val p.property _ (hZ p).2⟩⟩

theorem common (K : Type) [TopologicalSpace K] (h : Admissible b a η α) :
    Family K b a η (fun _ => α) :=
  ⟨fun _ => h,⟨_,h.compact,h.support,fun _ => Subset.rfl⟩,
    fun k => (h.smooth.continuous_iteratedDeriv k (by simp)).comp continuous_snd⟩

end SingleControl.JointWall
