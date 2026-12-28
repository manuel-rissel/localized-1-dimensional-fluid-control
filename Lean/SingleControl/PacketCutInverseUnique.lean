module
public import SingleControl.PacketCutInverseRoute
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Determinism of arbitrary elementary routes

The append trees certifying two executions may differ. Put both in
list order and compare their integral curves on each whole leg.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric
open scoped ContDiff

variable {U : Set ℝ} {b : ℝ × ℝ} {C D : Set (ℝ × ℝ)}
    {W V : List (Leg U)} {x y z x' y' : ℝ × ℝ}

theorem leg_unique {l : Leg U} {u v : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (l.velocity b (u t)) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (l.velocity b (v t)) t)
    (he : u 0 = v 0) : EqOn u v (Icc (0:ℝ) 1) := by
  have hu' := HasDerivAt.continuousOn hu
  have hv' := HasDerivAt.continuousOn hv
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'
  let E := closedBall (0 : ℝ × ℝ) (max A B)
  have hE : IsCompact E := isCompact_closedBall _ _
  obtain ⟨L,hL⟩ := (leg_velocity_smooth l b).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) hE
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => l.velocity b) (s := fun _ => E) (fun _ _ => hL)
    hu' (fun t ht => (hu _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hA t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    hv' (fun t ht => (hv _ (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.mpr
      ((hB t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))) he

inductive OrderedRoute (b : ℝ × ℝ) (C : Set (ℝ × ℝ)) :
    List (Leg U) → (ℝ × ℝ) → (ℝ × ℝ) → Prop where
  | nil {x : ℝ × ℝ} (hx : x ∈ C) : OrderedRoute b C [] x x
  | cons {W : List (Leg U)} {y : ℝ × ℝ} (l : Leg U) (u : ℝ → ℝ × ℝ)
      (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (l.velocity b (u t)) t)
      (hc : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ C)
      (h : OrderedRoute b C W (u 1) y) : OrderedRoute b C (l :: W) (u 0) y

theorem OrderedRoute.append (h : OrderedRoute b C W x y) (k : OrderedRoute b C V y z) :
    OrderedRoute b C (W ++ V) x z := by
  induction h with
  | nil => exact k
  | cons l u hu hc _ ih => exact .cons l u hu hc (ih k)

theorem OrderedRoute.route (h : OrderedRoute b C W x y) : Route b C W x y := by
  induction h with
  | nil hx => exact .nil hx
  | cons l u hu hc _ ih => exact (Route.leg l u hu hc).append ih

theorem route_ordered (h : Route b C W x y) : OrderedRoute b C W x y := by
  induction h with
  | nil hx => exact .nil hx
  | leg l u hu hc => exact .cons l u hu hc (.nil (hc _ (right_mem_Icc.mpr zero_le_one)))
  | append _ _ ih ik => exact ih.append ik

theorem OrderedRoute.compare (h : OrderedRoute b C W x y)
    (k : OrderedRoute b D W x' y') (he : x = x') :
    y = y' ∧ OrderedRoute b (C ∩ D) W x y := by
  induction h generalizing x' y' with
  | nil hx =>
    cases k with
    | nil hx' => exact ⟨he,.nil ⟨hx,he.symm ▸ hx'⟩⟩
  | cons l u hu hc _ ih =>
    cases k with
    | cons _ v hv hd hk =>
      have eq := leg_unique hu hv he
      obtain ⟨hy,hr⟩ := ih hk (eq (right_mem_Icc.mpr zero_le_one))
      exact ⟨hy,.cons l u hu (fun t ht => ⟨hc _ ht,by rw [eq ht]; exact hd _ ht⟩) hr⟩

/-- Endpoint uniqueness, without any common a priori bound on the routes. -/
theorem route_unique (h : Route b C W x y) (k : Route b D W x z) : y = z :=
  ((route_ordered h).compare (route_ordered k) rfl).1

/-- Both spatial constraints hold simultaneously on every partial leg. -/
theorem route_inter (h : Route b C W x y) (k : Route b D W x z) :
    Route b (C ∩ D) W x y :=
  ((route_ordered h).compare (route_ordered k) rfl).2.route

theorem route_split (h : Route b C (W ++ V) x y) :
    ∃ z, Route b C W x z ∧ Route b C V z y := by
  have ho := route_ordered h
  clear h
  induction W generalizing x with
  | nil =>
    have hx : x ∈ C := by
      suffices ∀ {A : List (Leg U)} {p q}, OrderedRoute b C A p q → p ∈ C from this ho
      intro A p q hr
      cases hr with
      | nil hp => exact hp
      | cons _ _ _ hc _ => exact hc _ (left_mem_Icc.mpr zero_le_one)
    exact ⟨x,.nil hx,ho.route⟩
  | cons l W ih =>
    rw [List.cons_append] at ho
    cases ho with
    | cons _ u hu hc h =>
      obtain ⟨z,hz,hz'⟩ := ih h
      exact ⟨z,(Route.leg l u hu hc).append hz,hz'⟩

end SingleControl.PacketCut
