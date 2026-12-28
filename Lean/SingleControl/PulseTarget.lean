module

public import SingleControl.PulseInputs

/-!
# Uniqueness of an effective endpoint
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1100000

variable {L δ x y T K M b : ℝ} {m : ℕ} {A E Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {φ : Fin m → ℝ → ℝ} {d : ListData m}
  {l : VelocityInterpolation (interior A) K} {v : Inputs (interior A) T}
  {tube : Tube f A E δ}

def Target (tube : Tube f A E δ) (Y : Plane → Plane) (φ : Fin m → ℝ → ℝ) (d : ListData m)
    (x y : ℝ) (l : VelocityInterpolation (interior A) K)
    (v : Inputs (interior A) T) (z : X (interior A)) : Prop :=
  ∃ (D : Fin m → Scalar (interior A) →L[ℝ] ℝ) (G : Load (interior A) T)
    (w : V (interior A) T) (W : ℝ → H (interior A)),
    (∀ j, WallFunctional tube Y d φ j (D j)) ∧ Effective d D x y G ∧
    Path l 1 v.x w (v.F+G+v.B w) W ∧ val (interior A) z = W T

private theorem equal_load {Ω : Set Plane} {D : Fin m → Scalar Ω →L[ℝ] ℝ}
    {G G' : Load Ω T} (h : Effective d D x y G) (h' : Effective d D x y G') :
    G = G' := by
  apply Lp.ext
  filter_upwards [h,h'] with t ht ht'
  exact ContinuousLinearMap.ext (fun z => (ht z).trans (ht' z).symm)

theorem Target.unique (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) (hT : 0 ≤ T) (hb : Bounded v.B M)
    {z z' : X (interior A)} (h : Target tube Y φ d x y l v z)
    (h' : Target tube Y φ d x y l v z') : z = z' := by
  obtain ⟨D,G,w,W,hD,hG,hw,hz⟩ := h
  obtain ⟨D',G',w',W',hD',hG',hw',hz'⟩ := h'
  have h₁ : D' = D := funext fun j =>
    (tube.response_functional dom hY hφ hper hs j).unique (hD' j) (hD j)
  subst D'
  have h₂ := equal_load hG' hG
  subst G'
  have h₃ := unique_graph dom hT hb (F := v.F+G) (x := v.x) (l := l)
    (u := w') (w := w) ⟨W',hw'⟩ ⟨W,hw⟩
  subst w'
  have he := (hw.equation T (right_mem_Icc.mpr hT) (z-z')).trans
    (hw'.equation T (right_mem_Icc.mpr hT) (z-z')).symm
  have h₄ : ⟪val (interior A) (z-z'),val (interior A) (z-z')⟫_ℝ = 0 := by
    rw [map_sub,hz,hz',inner_sub_right]
    rw [map_sub,hz,hz'] at he
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (val_injective dom.isOpen
    ((inner_self_eq_zero.mp h₄).trans (map_zero _).symm))

end SingleControl.Pulse.Cartesian
