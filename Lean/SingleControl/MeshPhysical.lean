module
public import SingleControl.MeshBudget
public import SingleControl.ConeHeatRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical realization between consecutive jumps -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

variable [CompactSpace K] [T2Space K] [CompactSpace L] [T2Space L]

/-- A common continuous choice of controls for one whole interval. The
comparison is with every effective reading on that interval. -/
theorem Slot.physical (h : Slot p φ I A G D) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hi : a ∉ I) (hj : b ∉ I)
    (hη : 0 < η) (hε : 0 < ε) (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ B, Budget a b A B 0 η ∧ ∃ Z : C(K × L,Scalar Ω), ∀ k y,
      Acts dom c Y φ a b (F k) (B y) (X k) (Z (k,y)) ∧
      ∀ q, ReadsPart dom Y a b (X k) (F k) (A y) ((G+D) y) q → ‖Z (k,y)-q‖ < ε := by
  have hq : a+(b-a) = b := add_sub_cancel _ _
  have he := hq.le.trans ht
  have hd := sub_pos.mpr hab
  obtain ⟨J,U,H,W,hu,hc,hg⟩ := h.restrict ha he hi (by rwa [hq])
  obtain ⟨f,hf⟩ := restrict_drive Ω ha hd.le he
  have hin := hu.bg.inner
  rw [sub_self] at hin
  obtain ⟨B,⟨J',hB⟩,hb,hw,hz⟩ :=
    Cone.Passive.realization dom hY hφ hne hd hη hε X (f.comp F)
      hu.bg H W hu.trace hu.cone hu.bg.compact hin hu.off
  obtain ⟨P,hP,Z,hZ⟩ := actual_response dom hY hφ hd hB X (f.comp F) F (fun k => hf (F k))
  have hm (y) := (h.bg.valid y).smooth.continuous
  refine ⟨_,budget_of_local ha hab.le hm hB hc hb hw,Z,?_⟩
  intro k y
  have hl := (hZ k y).2
  rw [hq] at hl
  refine ⟨hl,?_⟩
  rintro q ⟨v,g,hv,hv',hr⟩
  have hv₁ : v = f (F k) := Lp.ext (hv.trans (hf (F k)).symm)
  have hv₂ : g = (H+W) y := Lp.ext (hv'.trans (hg y).symm)
  subst v g
  exact hz k y (P y) (hP y) _ _ (hZ k y).1 (reads_eq_on hr (hc y).symm)

end SingleControl.Mesh
