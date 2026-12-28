module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.EnergyConvergence
public import ControlFoundations.ForceDensity

/-!
# Smooth reference sequences for the weak uniqueness proof

Convergence of the data supplies a uniform bound on the integrated H¹
cost in the exponential. The estimate only compares the smooth references
to one another. A subsequent comparison with any weak solution therefore
has a constant independent of the approximation index.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.EnergyComparison

open Set Filter MeasureTheory FlowAnalysis Registry PhysicalObservations
open RealSmoothSobolev PhysicalPhaseSpace PhysicalForcedReference
open ForcedEnergyEstimate EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {x : L2} {f u : ℝ → L2}

/-- Smooth solutions with independently approximated initial velocity and force. -/
theorem comparison_sequence {r : ℕ} (hν : 0 < ν) (hx : Velocity x)
    (hf : PrescribedForce r T f) :
    ∃ v : ℕ → Reference (ν / period ^ 2) T,
      Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x) ∧
      Tendsto (fun n => ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨w,hw,hw'⟩ := initial_sequence hx
  obtain ⟨F,hF⟩ := ForceDensity.sequence hf
  let D := ConstructedSmoothEvolution.smoothForce (ν / period ^ 2)
    (div_pos hν (sq_pos_of_pos period_pos))
  let v := fun n => D.reference (w n) (hw n) (F n) T
  have hi (n : ℕ) : (v n).state 0 = w n := D.reference_initial _ _ _ _
  refine ⟨v,?_,hF⟩
  simpa only [velocity,hi] using hw'

private theorem compare_cost (u v : Reference ν T) :
    (∫ s in Icc (0 : ℝ) T, ‖realize 1 (u.state s)‖ ^ 2) ≤
      2 * ((∫ s in Icc (0 : ℝ) T, ‖realize 1 (u.state s) - realize 1 (v.state s)‖ ^ 2) +
        ∫ s in Icc (0 : ℝ) T, ‖realize 1 (v.state s)‖ ^ 2) := by
  have hi (w : Reference ν T) :
      IntegrableOn (fun s => ‖realize 1 (w.state s)‖ ^ 2) (Icc 0 T) :=
    ((w.state_continuousOn 1).norm.pow 2).integrableOn_compact isCompact_Icc
  have hd : IntegrableOn (fun s => ‖realize 1 (u.state s) - realize 1 (v.state s)‖ ^ 2)
      (Icc 0 T) :=
    (((u.state_continuousOn 1).sub (v.state_continuousOn 1)).norm.pow 2).integrableOn_compact
      isCompact_Icc
  rw [← integral_add hd (hi v), ← integral_const_mul]
  apply integral_mono (hi u) ((hd.add (hi v)).const_mul _)
  intro s
  let a := realize 1 (u.state s)
  let b := realize 1 (v.state s)
  change ‖a‖ ^ 2 ≤ 2 * (‖a - b‖ ^ 2 + ‖b‖ ^ 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2
  nlinarith only [h, sq_nonneg (‖a - b‖ - ‖b‖)]

theorem eventual_cost_bound (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (v : ℕ → Reference (ν / period ^ 2) T)
    (hx : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2) atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ᶠ n in atTop, (∫ s in Icc (0 : ℝ) T, ‖realize 1 ((v n).state s)‖ ^ 2) ≤ M := by
  have h := reference_cauchy (div_pos hν (sq_pos_of_pos period_pos)) hT v
    (initial_cauchy (fun n => (v n).state 0) hx)
    (force_cauchy hf (fun n => (v n).force) hh)
  obtain ⟨N,hN⟩ := h 1 zero_lt_one
  refine ⟨2 * (1 + ∫ s in Icc (0 : ℝ) T, ‖realize 1 ((v N).state s)‖ ^ 2),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (compare_cost (v n) (v N)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hN n hn N le_rfl 0 ⟨le_rfl,hT.le⟩).2.le le_rfl) (by norm_num))

/-- Any curve satisfying the relative estimate against these references
is their uniform limit on the entire interval, including both endpoints. -/
theorem uniform_of_comparison (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) (v : ℕ → Reference (ν / period ^ 2) T)
    (hx : Tendsto (fun n => velocity (v n) 0) atTop (𝓝 x))
    (hh : Tendsto (fun n => ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2) atTop (𝓝 0))
    (he : ∀ n, ∀ t ∈ Icc 0 T, ‖u t - velocity (v n) t‖ ^ 2 ≤
      Real.exp ((2 + 2 * (ν / period ^ 2)) * T + rate (ν / period ^ 2) *
        (∫ s in Icc (0:ℝ) T, ‖realize 1 ((v n).state s)‖ ^ 2)) *
      (‖x - velocity (v n) 0‖ ^ 2 + ∫ s in Icc (0:ℝ) T, ‖f s - drive (v n) s‖ ^ 2)) :
    TendstoUniformlyOn (fun n => velocity (v n)) u atTop (Icc 0 T) := by
  obtain ⟨M,hM⟩ := eventual_cost_bound hν hT hf v hx hh
  let B := Real.exp ((2 + 2 * (ν / period ^ 2)) * T + rate (ν / period ^ 2) * M)
  have hlim : Tendsto (fun n => B * (‖velocity (v n) 0 - x‖ ^ 2 +
      ∫ s in Icc 0 T, ‖drive (v n) s - f s‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using
      ((((hx.sub (tendsto_const_nhds (x := x))).norm.pow 2).add hh).const_mul B)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hM,hlim.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn hn'
  intro t ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  apply (he n t ht).trans_lt
  simp_rw [norm_sub_rev x, norm_sub_rev (f _)]
  apply lt_of_le_of_lt _ hn'
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn
    (rate_nonneg (div_pos hν (sq_pos_of_pos period_pos)))))

end ControlFoundations.EnergyComparison
