module
public import SingleControl.SignedDeep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every particle lost by either physical cut starts in a thin strip -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}

variable {M N α : ℝ} {w : Wall L U} {A₁ A₂ : List (Action w f Ω)}
    {P : Coeff I} {b₀ : ↥F → ℝ}


theorem survivor_thin (hh : 0 < h) (hα : α ∈ Ioc (0:ℝ) 1) (hT : T ∈ Ioo (0:ℝ) 1)
    (ht : travel dom p (retreat b₀) ≤ 1)
    (hc : ∀ y ∈ Cut.initial m.flow (closure Ω) (α*T*h),
      Clear dom p A₁ ([] : Coeff I) h T M y)
    (hc' : ∀ y ∈ Cut.initial m.flow (closure Ω) (T*h),
      Clear dom p A₂ (retreat b₀) h T M y)
    (hM : 0 ≤ M) (hm : moveBound m M ≤ N) :
    Motion.Thin Ω (CollarWave.survivors dom m A₁ A₂ α b₀ T h) (N*h) := by
  intro x hx
  by_contra! hn
  have hb := ball_inside hx.1 hn
  have h₀ : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded x)
  have h₁ : closedBall x ((m.A+M)*h) ⊆ Ω := by
    apply Subset.trans _ hb
    exact closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      ((show m.A+M ≤ moveBound m M by unfold moveBound; linarith).trans hm) hh.le)
  have hy := waves_deep hh hM ⟨mul_pos hα.1 hT.1,
    (mul_le_of_le_one_right hα.1.le hT.2.le).trans hα.2⟩ hc h₁
  let y := m.flow.Φ (α*T*h) (forward_waves A₁ x)
  let z := advance dom p (schedule F b₀ (T*h)) y
  have hy' : dist y x ≤ (m.A+M)*h := wave_distance hα hT hh hc hy
  have hz : dist z y ≤ h := probe_distance dom p b₀ hT hh ht y
  have h₂ : closedBall z ((m.A+M)*h) ⊆ Ω := by
    intro u hu
    apply hb
    rw [mem_closedBall]
    refine (dist_triangle4 _ z y _).trans
      ((add_le_add (add_le_add (mem_closedBall.mp hu) hz) hy').trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hh.le)
    unfold moveBound
    exact le_of_eq (by ring)
  exact hx.2 ⟨hy,waves_deep hh hM ⟨hT.1,hT.2.le⟩ hc' h₂⟩

end SingleControl.Signed
