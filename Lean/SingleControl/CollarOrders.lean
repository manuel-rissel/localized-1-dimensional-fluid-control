module

public import SingleControl.CollarActualProbe
public import SingleControl.SignedCutOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The signed schedule and the exact backward and forward probe orders
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

theorem times_retreat (b : ↥F → ℝ) (T h : ℝ) :
    times h (times T (retreat b)) = Signed.schedule F b (T*h) := by
  simp only [times,retreat,Signed.schedule,List.map_map,Function.comp_def,mul_comm,mul_left_comm]

theorem advance_list (dom : Domain Ω Γ) (p : Densities c) (b : Coeff I) (x : Plane) :
    Signed.advance dom p b x =
      Signed.walk dom p (b.reverse.map fun m => (m.1,-m.2)) x := by
  have h (P Q : Coeff I) (y : Plane) :
      Signed.walk dom p (P++Q) y = Signed.walk dom p Q (Signed.walk dom p P y) := by
    induction P generalizing y with
    | nil => rfl
    | cons e l ih => rcases e with ⟨k,r⟩; exact ih _
  induction b with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨k,r⟩
    rw [List.reverse_cons,List.map_append,h,Signed.advance,Function.comp_apply,ih]
    rfl

theorem walk_advance (dom : Domain Ω Γ) (p : Densities c) (b : ↥F → ℝ) (T h : ℝ) (x : Plane) :
    walk dom p h (times T (advance b)) x = Signed.advance dom p (Signed.schedule F b (T*h)) x := by
  rw [advance_list,walk]
  simp only [times,advance,Signed.schedule,List.map_reverse,List.reverse_reverse,List.map_map,
    Function.comp_def,mul_neg,mul_comm,mul_left_comm]

theorem away (dom : Domain Ω Γ) (c : Arcs Ω Γ) : Ω ⊆ (Reversal.inlet c)ᶜ := by
  rintro _ hx ⟨s,hs,rfl⟩
  exact (c.frontier_mem dom (Or.inl hs)).2 (dom.isOpen.interior_eq.symm ▸ hx)

theorem schedule_clear {b₀ : ↥F → ℝ} (hb : ∀ k, 0 < b₀ k) (hh : 0 < h) (ht : 0 < T)
    (he : ∀ x ∈ D, traces dom p h (Reversal.inlet c)ᶜ (times T (retreat b₀)) x) :
    Signed.path_clear dom p D (Signed.schedule F b₀ (T*h)) := by
  rw [← times_retreat]
  apply traces_clear _ hh he
  intro m hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k',_,rfl⟩ := List.mem_map.mp hk
  exact mul_pos (hb _) ht

end SingleControl.CollarWave
