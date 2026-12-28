module
public import SingleControl.Theorems.SmoothingFree
import Mathlib.Tactic.Positivity

/-! # First order control of the terminal velocity and curl on bounded data -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Smoothing
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reset
open scoped Topology InnerProductSpace
variable {Ω Γ : Set Plane} {ν K T B D C L E R : ℝ}
  {F G : ℝ → H Ω} {x y : H Ω}

open SingleControl.Cone.Rough SingleControl.Calibration
open SingleControl.Pulse.Cartesian SingleControl.Pulse

variable {s M : ℝ} {l : VelocityInterpolation Ω K}
  {j : Reset.Drive Ω T} {g g' : Lp (H1 Ω) 2 (time T)}
  {u v : Cone.Rough.V Ω T} {W U Z Z' : ℝ → H Ω}


private theorem transfer (hs : 0 ≤ s) (hT : s < T) {P η : ℝ}
    (a : Solution l 1 x Z' j g' u U) (b : Solution l 1 x Z j g v W)
    (hP : 0 ≤ P) (hη : 0 ≤ η)
    (he : ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤ P * η)
    (hl : val Ω (strongValue Ω (U T)) = U T ∧ val Ω (strongValue Ω (W T)) = W T ∧
      ‖strongValue Ω (U T)-strongValue Ω (W T)‖ ≤ L * ‖U s-W s‖ ∧
      ‖Mesh.vorticity Ω U T-Mesh.vorticity Ω W T‖ ≤ L * ‖U s-W s‖) :
    PathRate a b (max 1 L * P * η) := by
  have ht : ‖U s-W s‖ ≤ P * η :=
    ((a.trajectory-b.trajectory).norm_coe_le_norm ⟨s,hs,hT.le⟩).trans
      ((le_add_of_nonneg_right (norm_nonneg (u-v))).trans he)
  obtain ⟨hU,hW,hv,hz⟩ := hl
  have h₂ : L * ‖U s-W s‖ ≤ max 1 L * P * η :=
    (mul_le_mul (le_max_right _ _) ht (norm_nonneg _) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm
  have h₃ : P * η ≤ max 1 L * P * η :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hP (le_max_left _ _)) hη
  exact ⟨he.trans h₃,hU,hW,hv.trans h₂,hz.trans h₂⟩

/-- The constant is independent of the reference trajectory, input force,
wall signal and starting velocity in the indicated balls. Both solutions
are free on the last interval, with the same body force there. -/
theorem uniform_rate (dom : Domain Ω Γ) (hs : 0 ≤ s) (hT : s < T)
    (l : VelocityInterpolation Ω K) (hM : 0 ≤ M) (R : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ P ≥ 0, ∀ {x : H Ω} {j : Reset.Drive Ω T} {g : Lp (H1 Ω) 2 (time T)}
      {v : Cone.Rough.V Ω T} {W Z : ℝ → H Ω}
      (b : Solution l 1 x Z j g v W) (hb : Velocity T M Z),
      FinalBalance l s j v W → ‖x‖ ≤ R → ‖j‖ ≤ R → ‖g‖ ≤ R →
      ∀ {Z' U : ℝ → H Ω} {g' : Lp (H1 Ω) 2 (time T)} {u : Cone.Rough.V Ω T}
        {η : ℝ} (a : Solution l 1 x Z' j g' u U) (ha : Velocity T M Z'),
        FinalBalance l s j u U → 0 ≤ η → ‖ha.distanceProfile hb‖ ≤ D*η → ‖g'-g‖ ≤ B*η →
          PathRate a b (P*η) := by
  refine (data_lipschitz dom zero_lt_one (hs.trans hT.le) l M R hM).elim ?_
  intro C hC'
  refine (reference_bound dom zero_lt_one (hs.trans hT.le) l hM R).elim ?_
  intro E hE
  refine (free_lipschitz dom hs hT hE.1 R l).elim ?_
  intro L hL
  have hC := hC'.1
  let P := C*(D+B)
  have hP : 0 ≤ P := mul_nonneg hC.le (add_nonneg hD hB)
  refine ⟨max 1 L * P,mul_nonneg (le_max_of_le_left zero_le_one) hP,?_⟩
  intro x j g v W Z b hb hf hx hj hg Z' U g' u η a ha h₁ hη hd hgap
  have hc : ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤
      C*(‖ha.distanceProfile hb‖ + ‖g'-g‖) := by
    simpa only [sub_self,norm_zero,zero_add] using! hC'.2 a b ha hb hx hj hg
  have he : ‖a.trajectory-b.trajectory‖ + ‖u-v‖ ≤ P * η :=
    hc.trans ((mul_le_mul_of_nonneg_left (add_le_add hd hgap) hC.le).trans_eq
      (by rw [← add_mul,← mul_assoc]))
  exact transfer hs hT a b hP hη he (hL.2 hf h₁ (hE.2 b hb hx hj hg s ⟨hs,hT.le⟩) hj)

end SingleControl.Theorems.Smoothing
