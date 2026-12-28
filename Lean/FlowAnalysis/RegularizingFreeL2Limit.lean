module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RegularizingFreeStability

@[expose] public section

/-!
# The continuous L2 limit of regularizing free evolutions

The proved energy-based stability estimate makes a convergent initial-data
sequence uniformly Cauchy down to time zero. Completeness constructs its
limit, whose continuity and exact initial trace are proved here. Positive
time smoothness and the equation are supplied separately by the all-order
limit construction.
-/

noncomputable section

namespace FlowAnalysis.RegularizingFreeL2Limit

open Set Filter RealSmoothSobolev TorusSobolev TorusFourier RoughPhysicalTrajectories
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

local instance completeZero : CompleteSpace (Sobolev ((0 : ℕ) : ℝ)) :=
  completeSpace_of_nonneg (by norm_num)

variable {ν : ℝ} {x : Sobolev ((0 : ℕ) : ℝ)}
variable (xseq : ℕ → Sobolev ((0 : ℕ) : ℝ)) (D : ∀ n, RegularizingFreeCurve ν (xseq n))

def state (t : ℝ) : Sobolev ((0 : ℕ) : ℝ) :=
  limUnder atTop (fun n => (D n).state t)

theorem uniform_cauchy (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x)) (T : ℝ) :
    UniformCauchySeqOn (fun n t => (D n).state t) atTop (Icc 0 T) := by
  have hxi : CauchySeq (fun n => (xseq n).val) :=
    (((inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.tendsto x).comp hx).cauchySeq
  have h := RegularizingFreeStability.uniform_cauchy hν xseq D hxi T
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp h ε hε
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  rw [dist_eq_norm, SobolevScale.norm_eq_underlying_of_order_zero (by norm_num)]
  change ‖((D m).state t).val - ((D n).state t).val‖ < ε
  exact (by simpa only [dist_eq_norm] using hN m hm n hn t ht)

theorem tendstoUniformlyOn_state (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x)) (T : ℝ) :
    TendstoUniformlyOn (fun n t => (D n).state t) (state xseq D) atTop (Icc 0 T) := by
  have hc := uniform_cauchy xseq D hν hx T
  exact hc.tendstoUniformlyOn_of_tendsto (fun t ht => (hc.cauchySeq ht).tendsto_limUnder)

theorem state_initial (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x)) :
    state xseq D 0 = x := by
  have hl := (tendstoUniformlyOn_state xseq D hν hx 1).tendsto_at
    (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  apply tendsto_nhds_unique hl
  simpa only [RegularizingFreeCurve.initial] using hx

theorem continuousOn_state (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x)) :
    ContinuousOn (state xseq D) (Ici 0) := by
  intro t ht
  have hseq : ∀ n, ContinuousOn (D n).state (Icc 0 (t + 1)) :=
    fun n => (D n).continuous.mono (fun _ h => h.1)
  have hc := (tendstoUniformlyOn_state xseq D hν hx (t + 1)).continuousOn
    (Eventually.of_forall hseq).frequently
  apply (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
  have hb : Iic (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : t < t + 1))
  simpa only [Ici_inter_Iic] using inter_mem (self_mem_nhdsWithin : Ici (0 : ℝ) ∈ 𝓝[Ici 0] t) hb

theorem state_tendsto (hν : 0 < ν) (hx : Tendsto xseq atTop (𝓝 x)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (D n).state t) atTop (𝓝 (state xseq D t)) :=
  (tendstoUniformlyOn_state xseq D hν hx t).tendsto_at ⟨ht, le_rfl⟩

end FlowAnalysis.RegularizingFreeL2Limit
