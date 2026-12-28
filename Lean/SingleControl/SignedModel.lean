module
public import SingleControl.SignedSchedule

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the aligned packet model to the class and physical probe list -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate SingleControl.Inlet
variable {I : Set ℝ} {B : Band p t} {F : Finset (Probe I)}
  {i j : Fibre p t} {v₀ l₀ r₀ : ℝ}


open SingleControl.CollarWave (Window Persistent)
variable {U : Set ℝ}

theorem class_eq (a : Persistent dom B F U) (q : Window B U v₀) :
    (q.data a i).C j ↔ j ∈ tied dom B F i v₀ := by
  rw [q.class_iff a i j,mem_tied]
  exact ⟨fun h => ⟨h.1.symm,h.2.1.symm,fun k hk => (h.2.2 k hk).symm⟩,
    fun h => ⟨h.1.symm,h.2.1.symm,fun k hk => (h.2.2 k hk).symm⟩⟩

theorem schedule_eq (a : Persistent dom B F U) (q : Window B U v₀)
    (i j : Fibre p t) {u : ℝ} (hu : u ∈ q.levels) (b : ↥F → ℝ) (H : ℝ) :
    (schedule F b H).map (fun z => z.2 • observed dom B j z.1 u) =
      (PacketCut.undo (PacketCut.Probe (q.data a i).V b j u)).map (H • ·) :=
  schedule_order dom B j (a.inside (q.sub hu)) F b H

theorem schedule_ready (a : Persistent dom B F U) (q : Window B U v₀)
    {K : Set ℝ} {α d r N m H : ℝ} {b : ↥F → ℝ}
    (h : (q.data a i).Ready K α b d r N m)
    (hp : ∀ k ∈ F, Probe.permitted p (traces dom p Y) k) (hH : 0 ≤ H) :
    eligible dom p Y (schedule F b H) :=
  schedule_eligible hp h.bp hH

theorem stable_window (a : Persistent dom B F U) (q : Window B U v₀) (i : Fibre p t) :
    Stable dom B F i v₀ q.left q.right :=
  ⟨q.sub.trans a.inside,q.mem,fun j u hu => a.tied i j v₀ (q.sub q.mem) u (q.sub hu)⟩

/-- It suffices to obtain the availability estimate on an arbitrarily
small open interval about the center of the physical packet window. -/
theorem copies_of_windows
    (h : ∀ (I : Set ℝ) (F : Finset (Probe I)),
      (∀ k ∈ F, Probe.permitted p (traces dom p Y) k) →
      ∀ (U : Set ℝ) (_ : Persistent dom B F U) (v : ℝ) (q : Window B U v) (i : Fibre p t),
        ∃ a b, v ∈ Ioo a b ∧ Ioo a b ⊆ q.levels ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ B.a i '' Ioo a b → Available dom c Y p.u (copies dom B F i v φ)) :
    CopiesAvailable dom p Y B := by
  intro I F hp l r _ hi hw ht v hv i
  let a : Persistent dom B F (Ioo l r) := ⟨hi,hw,ht⟩
  obtain ⟨q⟩ := CollarWave.window_exists B isOpen_Ioo hi hv
  obtain ⟨l',r',hv',hi',hs⟩ := h I F hp _ a v q i
  exact ⟨l',r',hv',hi'.trans q.sub,hs⟩

end SingleControl.Signed
