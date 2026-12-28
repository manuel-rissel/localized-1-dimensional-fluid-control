module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.RoughTrajectoryStability
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Uniform L2 stability and Cauchy convergence of regularizing free curves

The stability factor depends on a bound for initial L2 energy, positive
viscosity, and the finite time horizon. Thus every Cauchy sequence of initial
L2 data gives a uniformly Cauchy sequence of the actual represented free
velocities on each compact nonnegative time interval.
-/

noncomputable section

namespace FlowAnalysis.RegularizingFreeStability

open Set Filter RealSmoothSobolev TorusSobolev RoughPhysicalTrajectories
open RegularizingFreeUniqueness RoughTrajectoryStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem state_energy_le {ν : ℝ} (hν : 0 < ν)
    {x y : Sobolev ((0 : ℕ) : ℝ)}
    (D : RegularizingFreeCurve ν x) (F : RegularizingFreeCurve ν y)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(D.state t).val - (F.state t).val‖ ^ 2 ≤
      Real.exp (8 * LadyzhenskayaEnergyComparison.constant * ‖y.val‖ ^ 2 / ν ^ 2 +
        2 * ν * t) * ‖x.val - y.val‖ ^ 2 := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith
  let w := trajectory D T hT
  let v := trajectory F T hT
  have h := free_energy_le w v hν (by norm_num)
    (fun _ => rfl) (fun _ => rfl) (t := t) ⟨ht, by dsimp only [T]; linarith⟩
  change ‖(D.extension t).val - (F.extension t).val‖ ^ 2 ≤ _ at h
  rwa [D.extension_eq ht, F.extension_eq ht] at h

def amplification (ν R T : ℝ) : ℝ :=
  Real.exp (4 * LadyzhenskayaEnergyComparison.constant * R / ν ^ 2 + ν * T)

theorem amplification_pos (ν R T : ℝ) : 0 < amplification ν R T := Real.exp_pos _

/-- A uniform L2 Lipschitz estimate on the full closed time interval.
`R` bounds only the comparison initial energy, not an evolved H1 norm. -/
theorem state_norm_le {ν : ℝ} (hν : 0 < ν)
    {x y : Sobolev ((0 : ℕ) : ℝ)}
    (D : RegularizingFreeCurve ν x) (F : RegularizingFreeCurve ν y)
    {R T t : ℝ} (hR : ‖y.val‖ ^ 2 ≤ R) (ht : t ∈ Icc 0 T) :
    ‖(D.state t).val - (F.state t).val‖ ≤
      amplification ν R T * ‖x.val - y.val‖ := by
  have h := state_energy_le hν D F ht.1
  have hC := LadyzhenskayaEnergyComparison.constant_nonneg
  have hexp : 8 * LadyzhenskayaEnergyComparison.constant * ‖y.val‖ ^ 2 / ν ^ 2 + 2 * ν * t ≤
      8 * LadyzhenskayaEnergyComparison.constant * R / ν ^ 2 + 2 * ν * T := by
    apply add_le_add
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (by positivity)) (sq_nonneg ν)
    · exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (sq_nonneg _))
  have hamp : amplification ν R T ^ 2 =
      Real.exp (8 * LadyzhenskayaEnergyComparison.constant * R / ν ^ 2 + 2 * ν * T) := by
    rw [amplification, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : ‖(D.state t).val - (F.state t).val‖ ^ 2 ≤
      (amplification ν R T * ‖x.val - y.val‖) ^ 2 := by
    rwa [mul_pow, hamp]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (amplification_pos ν R T).le (norm_nonneg _))).mp hs

/-- A uniformly bounded family of reference initial energies gives a
uniformly Cauchy family of actual L2 velocities whenever the data are Cauchy. -/
theorem uniform_cauchy_of_energy_bound {ν R : ℝ} (hν : 0 < ν)
    (x : ℕ → Sobolev ((0 : ℕ) : ℝ)) (D : ∀ n, RegularizingFreeCurve ν (x n))
    (hR : ∀ n, ‖(x n).val‖ ^ 2 ≤ R)
    (hx : CauchySeq (fun n => (x n).val)) (T : ℝ) :
    UniformCauchySeqOn (fun n t => ((D n).state t).val) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have hA := amplification_pos ν R T
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / amplification ν R T) (div_pos hε hA)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  rw [dist_eq_norm]
  calc
    _ ≤ amplification ν R T * ‖(x m).val - (x n).val‖ :=
      state_norm_le hν (D m) (D n) (hR n) ht
    _ < amplification ν R T * (ε / amplification ν R T) :=
      mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hN m hm n hn) hA
    _ = ε := by field_simp

/-- No separate uniform-energy assumption is needed: Cauchy initial L2
data are bounded, and the bound is fed into the proved energy estimate. -/
theorem uniform_cauchy {ν : ℝ} (hν : 0 < ν)
    (x : ℕ → Sobolev ((0 : ℕ) : ℝ)) (D : ∀ n, RegularizingFreeCurve ν (x n))
    (hx : CauchySeq (fun n => (x n).val)) (T : ℝ) :
    UniformCauchySeqOn (fun n t => ((D n).state t).val) atTop (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hx.isBounded_range.exists_norm_le
  apply uniform_cauchy_of_energy_bound hν x D (R := M ^ 2) _ hx T
  intro n
  exact pow_le_pow_left₀ (norm_nonneg _) (hM _ (mem_range_self n)) 2

end FlowAnalysis.RegularizingFreeStability
