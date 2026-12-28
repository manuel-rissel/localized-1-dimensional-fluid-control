module
public import SingleControl.MeshBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Inserting a jump in the integrated velocity equation -/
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
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

variable {τ' : Fin (n+1) → ℝ} {j : Fin (n+1) → H Ω} {q₀ : H Ω}

theorem Balance.cons (hm : StrictMono τ') (ha : a < τ' 0) (ht : τ' 0 < T)
    (h : IntervalLaw l D₀ M a (τ' 0) u U x.val q₀)
    (h' : Balance l D₀ M (τ' 0) v W (q₀+j 0) y (fun i : Fin n => τ' i.succ) (fun i : Fin n => j i.succ)) :
    Balance l D₀ M a (graft (τ' 0) u v) (graft (τ' 0) U W) x.val y τ' j := by
  refine ⟨graft_mem h.graph h'.graph,?_,by rw [graft_left ha,h.start],
    by rw [graft_right ht.le,h'.finish],?_,?_,?_⟩
  · rw [graft_rate]
    exact graft_mem (E := X Ω →L[ℝ] ℝ) h.load h'.load
  · intro t ht'
    rcases lt_or_ge t (τ' 0) with he|he
    · rw [graft_left he]
      exact h.tangent t ⟨ht'.1,he.le⟩
    rw [graft_right he]
    exact h'.tangent t ⟨he,ht'.2⟩
  · apply both (b := τ' 0)
    · filter_upwards [graft_prior a (τ' 0) U W,graft_prior a (τ' 0) u v,h.agrees]
        with t ht₁ ht₂ ht₃
      rw [ht₁,ht₂,ht₃]
    filter_upwards [graft_after (τ' 0) T U W,graft_after (τ' 0) T u v,h'.agrees]
      with t ht₁ ht₂ ht₃
    rw [ht₁,ht₂,ht₃]
  intro t hmt z
  rw [graft_rate]
  rcases lt_or_ge t (τ' 0) with he|he
  · have h₁ (i) : ¬ τ' i ≤ t := not_le.mpr (he.trans_le (hm.monotone (Fin.zero_le _)))
    simp only [h₁,ite_false,Finset.sum_const_zero,add_zero]
    rw [graft_left he,h.equation _ ⟨hmt.1,he.le⟩]
    apply congrArg (_ + ·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hmt.1]
    exact fun r hr => by simp only [graft_left (hr.2.trans_lt he)]
  have h₀ := h.equation _ (right_mem_Icc.mpr ha.le) z
  rw [h.finish] at h₀
  rw [graft_right he,h'.equation _ ⟨he,hmt.2⟩,inner_add_right,h₀,
    integrals_join h.load h'.load ha.le ⟨he,hmt.2⟩ z]
  conv_rhs => rw [Fin.sum_univ_succ]; simp only [he,ite_true]
  abel

end SingleControl.Mesh
