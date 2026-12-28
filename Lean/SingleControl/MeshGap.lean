module
public import SingleControl.MeshFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Replacing the end of a free interval by a prescribed impulse -/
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

variable [CompactSpace K] [T2Space K]

theorem Kick.gap (h : Kick dom c Y φ Q w e)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hη : 0 < η) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ β, Piece a b w (e+η) β ∧ ∃ Z W : C(K,Scalar Ω), ∀ k,
      Gap 1 (b-a) (fun t => F k (a+t)) (recover dom (X k)) (W k) ∧
      Acts dom c Y φ a b (F k) β (recover dom (X k)) (Z k) ∧ ‖Z k-Q (W k)‖ < ε := by
  have hd := sub_pos.mpr hab
  obtain ⟨f,hf⟩ := joint_drive ha hd.le (show a+(b-a) ≤ T by linarith) F
  let R : C(K,Data Ω (b-a)) := ⟨fun k => (recover dom (X k),f k),
    ((recover dom).continuous.comp X.continuous).prodMk f.continuous⟩
  obtain ⟨S,hS⟩ := initial_continuous dom zero_lt_one hd le_rfl
  obtain ⟨γ,hγ,δ,hδ,hg⟩ := h.finish (ha.trans_lt hab) ht hη he (S.comp R) F
  have hu := Cut.free_early dom zero_lt_one hd hγ (isCompact_range R.continuous) hS
  obtain ⟨r,hr,hv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hd hδ))).and hu).exists
  have h₁ := (lt_min_iff.mp hr.2).1
  have h₂ := (lt_min_iff.mp hr.2).2
  have har : a < b-r := by linarith
  have hbr : b-r < b := sub_lt_self _ hr.1
  obtain ⟨V,hV⟩ := coast dom ha har (hbr.le.trans ht) X F
  have hclose (k) : ‖V k-S.comp R k‖ < γ := by
    apply hv _ (mem_range_self k)
    rw [show b-a-r = b-r-a by ring]
    exact gap_force (hV k) (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right (by linarith : b-r-a ≤ b-a)) (hf k).symm)
  obtain ⟨β,hβ,Z,hZ⟩ := hg (b-r) ⟨max_lt (ha.trans_lt har) (by linarith),hbr⟩ V hclose
  refine ⟨β,?_,Z,S.comp R,?_⟩
  · simpa using (empty_piece a (b-r)).add hβ ha har.le hbr.le
  intro k
  refine ⟨gap_force (hS (R k)) (hf k),?_,(hZ k).2⟩
  have hc := free_acts dom c Y φ (F := F k) (a := a) (sub_pos.mpr har) (hV k)
  rw [add_sub_cancel] at hc
  simpa using Acts.join (empty_piece a (b-r)) hβ har.le hbr.le hc (hZ k).1

end SingleControl.Mesh
