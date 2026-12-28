module
public import SingleControl.PacketCutInverseODE
public import SingleControl.WavePacketMotions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The signed inverse list and inverse maps for bounded executions -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Metric Filter
open scoped NNReal ContDiff Topology

variable {U : Set ℝ} {b : ℝ × ℝ} {C : Set (ℝ × ℝ)} {W : List (Leg U)}
    {x y : ℝ × ℝ} {H : Ham} {M d R : ℝ}

theorem field_lipschitz (h : Smooth H) (hp : Function.Periodic H (2*Real.pi))
    (hz : ∀ x D, D ≤ d ∨ R ≤ D → H x D = 0) :
    ∃ K : ℝ≥0, LipschitzWith K (field H) := by
  have hc : Continuous (fderiv ℝ (field H)) :=
    (h.field_smooth.fderiv_right (m := ∞) (by simp)).continuous
  have hC : IsCompact (Icc 0 (2 * Real.pi) ×ˢ Icc d R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨|A|,abs_nonneg _⟩,lipschitzWith_of_nnnorm_fderiv_le
    (h.field_smooth.differentiable (by simp)) ?_⟩
  intro z
  change ‖fderiv ℝ (field H) z‖ ≤ |A|
  by_cases ho : z.2 < d ∨ R < z.2
  · have he : field H =ᶠ[𝓝 z] (fun _ => 0) := by
      have op : IsOpen {p : ℝ × ℝ | p.2 < d ∨ R < p.2} :=
        (isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)
      filter_upwards [op.mem_nhds ho] with p h'
      exact field_off_band hz h'
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero]
    exact abs_nonneg _
  have hd : z.2 ∈ Icc d R := ⟨le_of_not_gt fun a => ho (.inl a),le_of_not_gt fun a => ho (.inr a)⟩
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico (mul_pos two_pos Real.pi_pos) z.1 0
  rw [zero_add,zsmul_eq_mul] at hm
  let p : ℝ × ℝ := (z.1 - m * (2 * Real.pi),z.2)
  have he : p + turn m = z := by ext <;> simp [p,turn]
  have ht : (fun x => field H (x + turn m)) = field H := funext fun x => field_turn h hp x m
  have hd' : fderiv ℝ (field H) z = fderiv ℝ (field H) p := by
    rw [← he, ← fderiv_comp_add_right, ht]
  rw [hd']
  exact (hA p ⟨Ico_subset_Icc_self hm,hd⟩).trans (le_abs_self _)

def negateLeg (l : Leg U) : Leg U := {l with time := -l.time}

def inverse (W : List (Leg U)) : List (Leg U) := W.reverse.map negateLeg

theorem inverse_append (A B : List (Leg U)) :
    inverse (A ++ B) = inverse B ++ inverse A := by simp [inverse]

theorem inverse_inverse (W : List (Leg U)) : inverse (inverse W) = W := by
  have hi : negateLeg (U := U) ∘ negateLeg = id := by
    funext l
    simp [negateLeg]
  simp [inverse,List.map_reverse,hi]

theorem negate_velocity (l : Leg U) (b y : ℝ × ℝ) :
    (negateLeg l).velocity b y = -(l.velocity b y) := by
  unfold Leg.velocity
  exact neg_smul _ _

theorem reverse_route (h : Route b C W x y) : Route b C (inverse W) y x := by
  induction h with
  | nil hx => exact .nil hx
  | append _ _ ih ik =>
    rw [inverse_append]
    exact ik.append ih
  | leg l u hu hc =>
    have ht (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [h.2],by linarith [h.1]⟩
    have hv (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun s => u (1-s))
        ((negateLeg l).velocity b (u (1-t))) t := by
      rw [negate_velocity]
      exact reflect_deriv (hu _ (ht t h))
    simpa only [inverse,List.reverse_singleton,List.map_singleton,sub_self,sub_zero] using Route.leg (negateLeg l) (fun s => u (1-s))
      hv (fun t h => hc _ (ht t h))

theorem leg_velocity_smooth (l : Leg U) (b : ℝ × ℝ) :
    ContDiff ℝ ∞ (l.velocity b) := by
  have hs : Smooth (if l.sine then imPart (mode l.n) else rePart (mode l.n)) := by
    split
    · exact Complex.imCLM.contDiff.comp (wave_smooth l.n |(l.n:ℤ)|)
    · exact Complex.reCLM.contDiff.comp (wave_smooth l.n |(l.n:ℤ)|)
  exact (contDiff_const (c := l.time)).smul ((contDiff_const (c := l.a b.2 * b.1)).smul hs.field_smooth)

/-- A single continuous injective map sends every bounded route endpoint
to its starting point. It is never necessary to assume global existence of
the untruncated elementary flows. -/
theorem route_pullback (b : ℝ × ℝ) (hm : 0 ≤ M) (W : List (Leg U)) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, Continuous F ∧ Function.Injective F ∧
      ∀ C : Set (ℝ × ℝ), (∀ z ∈ C, ‖z‖ ≤ M) →
      ∀ x y, Route b C W x y → F y = x := by
  choose G hG hi hg using fun l : Leg U => inverse_endpoint (leg_velocity_smooth l b) hm
  let P (W : List (Leg U)) (z : ℝ × ℝ) := W.foldr G z
  have hf (V : List (Leg U)) : Continuous (P V) ∧ Function.Injective (P V) := by
    induction V with
    | nil => exact ⟨continuous_id,Function.injective_id⟩
    | cons l V ih => exact ⟨(hG l).comp ih.1,(hi l).comp ih.2⟩
  refine ⟨P W,(hf W).1,(hf W).2,?_⟩
  intro D hD x y h
  induction h with
  | nil => rfl
  | leg l u hu hc => exact hg l u hu (fun t ht => hD _ (hc _ ht))
  | @append A B x y z _ _ ih ik =>
    rw [show P (A ++ B) z = P A (P B z) by simp only [P,List.foldr_append],ik,ih]

end SingleControl.PacketCut
