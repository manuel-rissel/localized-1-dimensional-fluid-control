module
public import SingleControl.PacketCutInverseRoute
public import SingleControl.PacketCutSlope
import Mathlib.Tactic.Linarith

/-! # Flattening a mesh, in either orientation -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word
open scoped ContDiff

variable {U K : Set ℝ} {J : Type} {w : J → ℝ → ℝ} {j : J}
  {F G : List (Leg U)} {b z y : Pt} {κ d T ε c : ℝ} {H : Ham}

def tiles (F : List (Leg U)) : ℕ → List (Leg U)
  | 0 => []
  | n+1 => tiles F n ++ F

theorem tiles_left (F : List (Leg U)) (n : ℕ) : tiles F (n+1) = F ++ tiles F n := by
  induction n with
  | zero => simp [tiles]
  | succ n ih => rw [tiles,ih,List.append_assoc,← ih,tiles]

theorem inverse_tiles (F : List (Leg U)) (n : ℕ) : inverse (tiles F n) = tiles (inverse F) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tiles,inverse_append,ih,← tiles_left]

theorem route_enlarge {C D : Set Pt} (h : Route b C F z y) (hs : C ⊆ D) : Route b D F z y := by
  induction h with
  | nil hx => exact .nil (hs hx)
  | leg l u hu hc => exact .leg l u hu fun s hs' => hs (hc s hs')
  | append _ _ ih ik => exact ih.append ik

theorem route_end {C : Set Pt} (h : Route b C F z y) : y ∈ C := by
  induction h with
  | nil hx => exact hx
  | leg _ _ _ hc => exact hc _ (right_mem_Icc.mpr zero_le_one)
  | append _ _ _ ik => exact ik

theorem flatten {u : ℝ → Pt} {n : ℕ} (h : TracksPath b F T ε κ n u)
    (ht : 0 < T) (hn : 0 < n) (he : 0 < ε) (hk : κ/2 < (u 0).2) :
    ∃ y, Route b {x | κ/2 < x.2 ∧ ∃ t : ℝ, dist x (u t) < ε}
      (tiles F n) (u 0) y ∧ dist y (u T) < ε := by
  obtain ⟨p,hp,he',hroute⟩ := h
  refine ⟨_,?_,he'⟩
  suffices ∀ i ≤ n, Route b {x | κ/2 < x.2 ∧ ∃ t : ℝ, dist x (u t) < ε}
      (tiles F i) (u 0) (p i) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [hp]
    exact .nil ⟨hk,0,by simpa using he⟩
  | succ i ih =>
    refine (ih (Nat.le_of_succ_le hi)).append (route_enlarge (hroute i hi) ?_)
    intro x hx
    refine ⟨hx.1,_,hx.2 _ (left_mem_Icc.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (by positivity)

/-- Conditions for the common amplitudes on the final band. -/
structure Levels (U K : Set ℝ) (w : J → ℝ → ℝ) (j : J) : Prop where
  openSet : IsOpen U
  compact : IsCompact K
  inside : K ⊆ U
  smooth : ∀ i, ContDiffOn ℝ ∞ (w i) U
  nonzero : ∀ t ∈ K, w j t ≠ 0
  ties : ∀ i, EqOn (w i) (w j) K ∨ ∀ t ∈ K, w i t ≠ w j t

/-- Both scripts have the prescribed mesh tracking property, including
arbitrary partial legs. Only F is stored as a control. -/
def Compiled (K : Set ℝ) (w : J → ℝ → ℝ) (j : J) (H : Ham)
    (d κ T ε : ℝ) (F : List (Leg U)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ L : List (Leg U), F = tiles L n ∧
    Motion K w j H d κ T ε 1 n L ∧ Motion K w j H d κ T ε (-1) n (inverse L)

/-- Depth and displacement during every leg, measured from the input
to this stage. Q is an additional endpoint test. -/
def Passage (b : Pt) (F : List (Leg U)) (z : Pt) (κ : ℝ) (Q : Pt → Prop) : Prop :=
  ∃ y, Route b {p | κ/4 < p.2 ∧ dist p z ≤ 22} F z y ∧ Q y

def Full (K : Set ℝ) (w : J → ℝ → ℝ) (κ : ℝ) (F : List (Leg U)) : Prop :=
  ∀ i, ∀ t ∈ K, ∀ z : Pt, κ ≤ z.2 → Passage (w i t,t) F z κ (fun _ => True)

theorem Passage.map {Q P : Pt → Prop} (h : Passage b F z κ Q) (f : ∀ y, Q y → P y) :
    Passage b F z κ P := by
  obtain ⟨y,hy,hq⟩ := h
  exact ⟨y,hy,f _ hq⟩

def Along (H : Ham) (z : Pt) (u : ℝ → Pt) : Prop :=
  u 0 = z ∧ ∀ s, HasDerivAt u (field H (u s)) s

/-- Run two autonomous pieces. The second piece restarts at the
actual endpoint of the first. -/
def Result (H G : Ham) (T ε : ℝ) (z y : Pt) : Prop :=
  ∃ u v : ℝ → Pt, Along H z u ∧ dist (v 0) (u T) < ε ∧
    Along G (v 0) v ∧ dist y (v 1) < ε

end SingleControl.PacketCut
