module
public import SingleControl.WavePacketFlow
public import SingleControl.WavePacketDecode

/-! # Extracting a common list of signed harmonic motions -/
@[expose] public noncomputable section
namespace SingleControl.WavePacket.Word
open Set

/-- A leg fixes the frequency, phase, smooth level amplitude and signed duration. -/
structure Leg (U : Set ℝ) where
  n : ℤ
  hn : n ≠ 0
  sine : Bool
  a : Slow U
  time : ℝ

variable {U : Set ℝ} {b : ℝ × ℝ} {X : VF} {W : Script} {T ε κ : ℝ}

/-- Evaluation at the frozen pair (weight, level). The leg clock is [0,1]. -/
def Leg.velocity (l : Leg U) (b y : ℝ × ℝ) : ℝ × ℝ :=
  l.time • ((l.a b.2 * b.1) •
    field (if l.sine then imPart (mode l.n) else rePart (mode l.n)) y)

/-- The entire two-dimensional execution must stay in C, including
between the endpoints of each elementary leg. -/
inductive Route (b : ℝ × ℝ) (C : Set (ℝ × ℝ)) :
    List (Leg U) → (ℝ × ℝ) → (ℝ × ℝ) → Prop where
  | nil {x} (hx : x ∈ C) : Route b C [] x x
  | leg (l : Leg U) (u : ℝ → ℝ × ℝ)
      (hu : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (l.velocity b (u t)) t)
      (hc : ∀ t ∈ Icc (0:ℝ) 1, u t ∈ C) : Route b C [l] (u 0) (u 1)
  | append {A B x y z} (h : Route b C A x y) (k : Route b C B y z) :
      Route b C (A ++ B) x z

def Leg.entry (l : Leg U) : VF × ℝ := (lift (.leaf l.n l.hn l.sine l.a),l.time)

theorem exists_leg (hX : X ∈ elementary U) (τ : ℝ) : ∃ l : Leg U, l.entry = (X,τ) := by
  obtain ⟨n,hn,sine,a,rfl⟩ := hX
  exact ⟨⟨n,hn,sine,a,τ⟩,rfl⟩

def chooseLeg (hX : X ∈ elementary U) (τ : ℝ) : Leg U :=
  Classical.choose (exists_leg hX τ)

theorem chooseLeg_entry (hX : X ∈ elementary U) (τ : ℝ) :
    (chooseLeg hX τ).entry = (X,τ) := Classical.choose_spec (exists_leg hX τ)

/-- Choose representatives once for the script, independent of the incident
point and branch. All entries encountered by a valid run are retained. -/
def plan (W : Script) : List (Leg U) := by
  classical
  exact W.flatMap fun p => if h : p.1 ∈ elementary U then [chooseLeg h p.2] else []

theorem plan_singleton (hX : X ∈ elementary U) (τ : ℝ) :
    plan (U := U) [(X,τ)] = [chooseLeg hX τ] := by
  classical
  simp [plan,hX]

theorem plan_append (U : Set ℝ) (W V : Script) :
    plan (U := U) (W ++ V) = plan W ++ plan V := List.flatMap_append

theorem Run.plan_entries {C : Set E} {x y : E} (h : Run (elementary U) C W x y) :
    (plan (U := U) W).map Leg.entry = W := by
  induction h with
  | nil => rfl
  | leg hX τ _ _ _ => simp [plan_singleton hX,chooseLeg_entry]
  | append _ _ ih ik => rw [plan_append,List.map_append,ih,ik]

theorem Leg.velocity_eq (l : Leg U) {τ : ℝ} (he : l.entry = (X,τ))
    {z : E} (hz : z.1 = (b,1)) :
    l.velocity b z.2 = τ • (X z).2 := by
  obtain ⟨hx,ht⟩ := Prod.mk.inj he
  rw [← hx, lift_leaf]
  simp [Leg.velocity,hz,ht]

theorem Run.route {C : Set E} {D : Set (ℝ × ℝ)} {x y : E}
    (h : Run (elementary U) C W x y) (hb : x.1 = (b,1))
    (hc : ∀ z ∈ C, z.2 ∈ D) : Route b D (plan (U := U) W) x.2 y.2 := by
  induction h with
  | nil hx => exact .nil (hc _ hx)
  | @leg X hX τ u hu hu' =>
    rw [plan_singleton hX]
    refine .leg (chooseLeg hX τ) (fun t => (u t).2) ?_ (fun t ht => hc _ (hu' t ht))
    intro t ht
    have hf := (leg_frozen hX hu t ht).trans hb
    rw [Leg.velocity_eq _ (chooseLeg_entry hX τ) hf]
    exact (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t (hu t ht)
  | append h _ ih ik =>
    rw [plan_append]
    exact (ih hb).append (ik (h.frozen.trans hb))

/-- Repeat the same finite list in every clock interval. Every point of
every leg has positive clearance and lies within ε of all target positions
in that interval. -/
def TracksPath (b : ℝ × ℝ) (W : List (Leg U)) (T ε κ : ℝ) (n : ℕ)
    (u : ℝ → ℝ × ℝ) : Prop :=
  ∃ p : ℕ → ℝ × ℝ, p 0 = u 0 ∧ dist (p n) (u T) < ε ∧
    ∀ i < n, Route b {y | κ/2 < y.2 ∧ ∀ t ∈ Icc (i*(T/n)) ((i+1:ℕ)*(T/n)),
      dist y (u t) < ε} W (p i) (p (i+1))

theorem Follows.route {n : ℕ} {u : ℝ → ℝ × ℝ}
    (h : Follows U (b,1) W T ε κ n u) :
    TracksPath b (plan (U := U) W) T ε κ n u := by
  obtain ⟨p,h₀,hT,hp⟩ := h
  exact ⟨p,h₀,hT,fun i hi => (hp i hi).route rfl fun _ hz => hz⟩

end SingleControl.WavePacket.Word
