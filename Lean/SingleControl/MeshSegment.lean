module
public import SingleControl.MeshResponse
import Mathlib.Tactic.Linarith

/-! # Continuous response to a restriction of a global program -/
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

variable [CompactSpace L]

theorem Slot.segment (h : Slot p φ I A G D) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hi : a ∉ I) (hj : b ∉ I) :
    ∃ R : C(Data Ω T × L,Scalar Ω), ∀ x y, ReadsPart dom Y a b x.1 x.2
      (A y) ((G+D) y) (R (x,y)) := by
  have hq : a+(b-a) = b := add_sub_cancel _ _
  have he := hq.le.trans ht
  obtain ⟨J,B,H,W,hb,hc,hg⟩ := h.restrict ha he hi (by rwa [hq])
  obtain ⟨S,hS⟩ := hb.response_map dom hY (sub_pos.mpr hab)
  obtain ⟨f,hf⟩ := restrict_drive Ω ha (sub_nonneg.mpr hab.le) he
  let Z (x : Data Ω T) : Data Ω (b-a) := (x.1,f x.2)
  have hz : Continuous Z := continuous_fst.prodMk (f.continuous.comp continuous_snd)
  exact ⟨⟨fun i => S (Z i.1) i.2,continuous_eval.comp
    ((S.continuous.comp (hz.comp continuous_fst)).prodMk continuous_snd)⟩,
    fun x y => ⟨_,_,hf x.2,hg y,reads_eq_on (hS (Z x) y) (hc y)⟩⟩

end SingleControl.Mesh
