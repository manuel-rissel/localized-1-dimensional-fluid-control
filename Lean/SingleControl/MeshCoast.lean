module
public import SingleControl.MeshKick
public import SingleControl.LastCutFree
public import SingleControl.LastCutCoast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Free evolution up to a prescribed clock time -/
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

open SingleControl.Pulse (primitive)

theorem empty_piece (a b : ℝ) : Piece a b 0 0 0 :=
  ⟨contDiff_const,by change IsCompact (tsupport (0 : ℝ → ℝ)); simp,by simp,by simp [primitive],by simp [primitive]⟩

theorem coast (dom : Domain Ω Γ) (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ Z : C(K,Scalar Ω), ∀ k, Gap 1 (b-a) (fun t => F k (a+t))
      (recover dom (X k)) (Z k) := by
  obtain ⟨S,hS⟩ := shifted_continuous dom zero_lt_one (sub_pos.mpr hab) ha
    (show (0:ℝ) ≤ 0 from le_rfl) (show a+(0+(b-a)) ≤ T by linarith)
  let R : C(K,Data Ω T) := ⟨fun k => (recover dom (X k),F k),
    ((recover dom).continuous.comp X.continuous).prodMk F.continuous⟩
  exact ⟨S.comp R,fun k => by simpa only [zero_add] using! hS (R k)⟩

theorem end_tolerance [CompactSpace K] (dom : Domain Ω Γ) (hb : 0 < b) (ht : b ≤ T) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ ρ > 0, ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∀ k z, ‖z-X k‖ < ρ →
      ∀ q, Gap 1 r (fun t => F k (b-r+t)) (recover dom z) q → ‖q-X k‖ < ε := by
  obtain ⟨f,hf⟩ := joint_drive (a := 0) le_rfl hb.le (by rwa [zero_add]) F
  obtain ⟨ρ,hρ,hh⟩ := Cut.short_finish dom zero_lt_one hb (isCompact_range X.continuous)
    (isCompact_range f.continuous) he
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hh.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)))
  refine ⟨ρ,hρ,δ,hδ,?_⟩
  intro r hr k z hz q hq
  obtain ⟨hu,hr'⟩ := h hr
  have hf' : ⇑(f k) =ᵐ[time b] ⇑(F k) := by simpa only [zero_add] using hf k
  exact hu _ (mem_range_self k) _ (mem_range_self k) _ hz q
    (gap_force hq (shift_ae (sub_nonneg.mpr hr'.2.le) (sub_add_cancel b r).le hf'.symm))

end SingleControl.Mesh
