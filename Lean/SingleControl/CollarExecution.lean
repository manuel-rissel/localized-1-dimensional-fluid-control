module

public import SingleControl.CollarDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A single physical impulse and its transport on the survivor set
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

/-- The precise motion, the common duration, and the induced linear
operator for all initial vorticities at once. -/
structure Execution (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω)
    (S : Set Plane) (G : Plane → Plane) (v : Cut.Passage Ω) (h M duration : ℝ) : Prop where
  transport : Signed.Transports v G S
  kick : Mesh.Kick dom c Y p.u (v.operator dom.isOpen) (-duration) duration
  moves : Calibration.Moves (closure Ω) S G h M
  step : Motion.Step Ω S v.active G (M*h)
  acts : ∀ z : Scalar Ω, Motion.Moves S v.active G z (v.operator dom.isOpen z)

def moveBound (m : Cut.OutwardLift p Y) (M : ℝ) := (m.A+M)+1+(m.A+M)

theorem execute {A₁ A₂ : List (Action (q.wall e a) f Ω)}
    (band : Band f Ω E δ R) (hY : ProfileLift p Y) (hh : 0 < h)
    (hcut : Cut.realizes m dom) (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (hp : ∀ k ∈ F, Probe.permitted p (Signed.traces dom p Y) k)
    (hb : ∀ k, 0 < b₀ k) (ht : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hN : 1 ≤ N) (hm : moveBound m M ≤ N) :
    ∃ v : Cut.Passage Ω, Execution dom p Y (survivors dom m A₁ A₂ α b₀ T h)
      (delivery dom m A₁ A₂ α b₀ T h) v h N ((α+1)*T*h) := by
  obtain ⟨v,hv,hk⟩ := Signed.both_kick (A := A₁) (A' := A₂)
    (a₀ := a) (B := B) (ho := isOpen_Ioo) (hi := q.sub.trans e.inside)
    hY band hcut (mul_pos (mul_pos hα.1 hT.1) hh) (mul_pos hT.1 hh)
    (fun _ hx => (hc _ hx).wave) (fun _ hx => (hc' _ hx).wave)
    (Signed.schedule_eligible hp hb (mul_pos hT.1 hh).le) (clear_schedule hb hh hT.1 hc')
  have he := calibrated_moves hv band.regular hN (fun x hx =>
    (survivor_distance hα hT hh ht hc hc' hx).trans (mul_le_mul_of_nonneg_right hm hh.le))
  rw [show (α+1)*T*h = α*T*h + T*h by ring]
  exact ⟨v,hv,hk,he.1,he.2,transported hv dom.isOpen⟩

end SingleControl.CollarWave
