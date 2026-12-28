module

public import SingleControl.CollarGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Displacement of every physical survivor, with constants independent of word length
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

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

theorem travel_times (dom : Domain Ω Γ) (p : Densities c) (b : Coeff I)
    (hT : 0 < T) : travel dom p (times T b) = travel dom p b * T := by
  induction b with
  | nil => simp [travel,times]
  | cons z b ih =>
    rcases z with ⟨k,r⟩
    simp only [times,travel,List.map_cons,List.sum_cons,abs_mul,abs_of_pos hT] at ih ⊢
    rw [ih]
    ring

theorem probe_distance (dom : Domain Ω Γ) (p : Densities c) (b₀ : ↥F → ℝ)
    (hT : T ∈ Ioo (0:ℝ) 1) (hh : 0 < h) (hb : travel dom p (retreat b₀) ≤ 1)
    (x : Plane) :
    dist (Signed.advance dom p (Signed.schedule F b₀ (T*h)) x) x ≤ h := by
  let y := Signed.advance dom p (Signed.schedule F b₀ (T*h)) x
  have hd : dist (walk dom p h (times T (retreat b₀)) y) y ≤ travel dom p
      (times T (retreat b₀))*h := traces_end (traces_distance dom p _ hh y)
  rw [walk,times_retreat,travel_times dom p _ hT.1,show Signed.walk dom p _ y = x
    from Signed.walk_advance _ _,dist_comm] at hd
  exact hd.trans (mul_le_of_le_one_left hh.le
    ((mul_le_of_le_one_right (travel_nonneg _ _ _) hT.2.le).trans hb))

theorem wave_distance (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ b h T M y)
    (hx : Signed.forward_waves A₁ x ∈ Cut.initial m.flow Ω (α*T*h)) :
    dist (m.flow.Φ (α*T*h) (Signed.forward_waves A₁ x)) x ≤ (m.A+M)*h := by
  have hd := (hc _ (show Signed.forward_waves A₁ x ∈
    Cut.initial m.flow (closure Ω) (α*T*h) from fun t ht => subset_closure (hx t ht))).back.1
  rw [Signed.waves_left,dist_comm] at hd
  have he := short_dist m.flow (α*T) hh (Signed.forward_waves A₁ x)
    (right_mem_Icc.mpr zero_le_one)
  rw [short_end,abs_of_pos (mul_pos hα.1 hT.1)] at he
  have hA : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded 0)
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (he.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA
      ((mul_le_of_le_one_right hα.1.le hT.2.le).trans hα.2)) hh.le)) hd)

theorem survivor_distance (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hb : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hx : x ∈ survivors dom m A₁ A₂ α b₀ T h) :
    dist (delivery dom m A₁ A₂ α b₀ T h x) x ≤ ((m.A+M)+1+(m.A+M))*h := by
  let y := m.flow.Φ (α*T*h) (Signed.forward_waves A₁ x)
  let z := Signed.advance dom p (Signed.schedule F b₀ (T*h)) y
  have h₁ : dist y x ≤ (m.A+M)*h := wave_distance hα hT hh hc hx.1
  have h₂ : dist z y ≤ h := probe_distance dom p b₀ hT hh hb y
  have h₃ := wave_distance (α := 1) (m := m) (A₁ := A₂) (b := retreat b₀)
    (M := M) ⟨zero_lt_one,le_rfl⟩ hT hh (by rw [one_mul];exact hc') (x := z)
    (by rw [one_mul];exact hx.2)
  rw [one_mul] at h₃
  rw [add_mul,add_mul (_ + M),one_mul]
  exact (dist_triangle4 _ z y _).trans (add_le_add (add_le_add h₃ h₂) h₁)

end SingleControl.CollarWave
