module
public import SingleControl.JointWallPositive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shrinking the positive compensation on a compact family of states -/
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


variable {u : Cut.OutwardLift m Y} {ℓ δ : ℝ}


theorem positive_small [CompactSpace K] (X : C(K,Scalar Ω))
    (Z : C(K × Icc (0:ℝ) 1,Scalar Ω))
    (h : ∀ k, ‖Z (k,⟨0,le_rfl,zero_le_one⟩)-X k‖ < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ i : Icc (0:ℝ) 1, i.val < ρ → ∀ k, ‖Z (k,i)-X k‖ < ε := by
  let o : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let U := {p : K × Icc (0:ℝ) 1 | ‖Z p - X p.1‖ < ε}
  have hu : IsOpen U :=
    isOpen_lt (Z.continuous.sub (X.continuous.comp continuous_fst)).norm continuous_const
  have hi : (univ : Set K) ×ˢ {o} ⊆ U := by
    rintro ⟨k,i⟩ ⟨_,hi⟩
    change i = o at hi
    subst i
    exact h k
  obtain ⟨V,W,_,hw,hV,hW,hU⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hu hi
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,min_le_right _ _,?_⟩
  intro i hi k
  have hm : i ∈ Metric.ball o ρ := by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |i.val-0| < ρ
    rw [sub_zero,abs_of_nonneg i.property.1]
    exact (lt_min_iff.mp hi).1
  exact hU (show (k,i) ∈ V ×ˢ W from ⟨hV (mem_univ k),hball hm⟩)

/-- The duration is chosen before specifying the small positive integral.
The physical trace is the prescribed single profile throughout. -/
theorem compensation (dom : Domain Ω Γ) (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ)
    [CompactSpace K] (ha : 0 ≤ a) (hd : 0 < d) (ht : a+d ≤ T) (he : 0 < ε)
    (X : C(K,Scalar Ω)) (F : C(K,Drive Ω T)) :
    ∃ r ∈ Ioo 0 d, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ℓ ∈ Ioo 0 ρ, ∃ α, Piece a (a+r) ℓ ℓ α ∧
        ∃ Z : C(K,Scalar Ω), ∀ k,
          Acts dom c Y φ a (a+r) (F k) α (recover dom (X k)) (Z k) ∧
          ‖Z k-X k‖ < ε := by
  obtain ⟨r,hr,hfree⟩ := short_free dom ha hd ht he X F
  obtain ⟨f,hf⟩ := joint_drive ha hr.1.le (by linarith [hr.2] : a+r ≤ T) F
  obtain ⟨G,hG,Z,hZ⟩ := actual_response dom hY hφ hr.1 (positive_background hr.1)
    ((recover dom).comp X) f F hf
  let o : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  have h₀ (k) : ‖Z (k,o)-X k‖ < ε := by
    have hg := (hZ k o).1.free hr.1 (hG o) (fun _ => by simp [o,positive])
    exact hfree k _ (gap_force hg (hf k))
  obtain ⟨ρ,hρ,hρ',hs⟩ := positive_small X Z h₀
  refine ⟨r,hr,ρ,hρ,?_⟩
  intro ℓ hℓ
  let i : Icc (0:ℝ) 1 := ⟨ℓ,hℓ.1.le,hℓ.2.le.trans hρ'⟩
  refine ⟨_,(positive_piece hr.1 i.property).shift ha hr.1,
    ⟨fun k => Z (k,i),Z.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun k => ⟨(hZ k i).2,hs i hℓ.2 k⟩⟩

end SingleControl.JointWall
