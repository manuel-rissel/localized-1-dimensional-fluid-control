module
public import SingleControl.JointWallSlide

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing a short free time uniformly on compact data -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {J : Set ℝ} {L : Type} [TopologicalSpace L] {B : L → ℝ → ℝ}


theorem short_free (dom : Domain Ω Γ) [CompactSpace K] (ha : 0 ≤ a)
    (hd : 0 < d) (ht : a+d ≤ T) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (f : C(K,Drive Ω T)) :
    ∃ r ∈ Ioo 0 d, ∀ k q,
      Gap 1 r (fun t => f k (a+t)) (recover dom (X k)) q → ‖q-X k‖ < ε := by
  have hT := (add_pos_of_nonneg_of_pos ha hd).trans_le ht
  obtain ⟨S,hS⟩ := slide_map Ω T
  have hc := ((isCompact_range f.continuous).prod
    (isCompact_Icc (a := 0) (b := T))).image S.continuous
  obtain ⟨ρ,hρ,h⟩ := Cut.short_finish dom zero_lt_one hT
    (isCompact_range X.continuous) hc he
  obtain ⟨r,hr,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and h).exists
  have hrt : r ≤ T := by linarith [hr.2]
  have hs : T-r+r ≤ T := (sub_add_cancel _ _).le
  refine ⟨r,hr,?_⟩
  intro k q hq
  let s := T-r-a
  have hm : s ∈ Icc 0 T := by constructor <;> unfold s <;> linarith [hr.1,hr.2]
  have hf : (fun t => f k (a+t)) =ᵐ[time r] fun t => S (f k,s) (T-r+t) := by
    filter_upwards [shift_ae (sub_nonneg.mpr hrt) hs (hS (f k) s),
      ae_restrict_mem measurableSet_Icc] with t ht' hi
    rw [ht',Cut.slide,show T-r+t-s = a+t by unfold s; ring,indicator_of_mem]
    exact ⟨add_nonneg ha hi.1,by linarith [hi.2,hr.2]⟩
  exact h _ (mem_range_self k) _ (mem_image_of_mem S (mk_mem_prod (mem_range_self k) hm))
    _ (by simpa using hρ) _ (gap_force hq hf)

end SingleControl.JointWall
