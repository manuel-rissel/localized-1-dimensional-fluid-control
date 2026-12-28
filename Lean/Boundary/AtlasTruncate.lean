module

public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Spaces.Sobolev.Calculus.Composition.LocalLipschitz
public import PDE.Analysis.MeasureTheory.DominatedLp
public import PDE.Analysis.Calculus.Truncation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Truncation of a locally Sobolev potential

A global square-integrability assumption on the potential is unnecessary.
Clamp the potential between −k and k. The local Lipschitz chain rule
identifies its gradient. Since the clamp is the identity near every fixed
value for all sufficiently large k, the gradients converge strongly in L²
by dominated convergence. No boundary regularity is used.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open MeasureTheory Filter Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Calculus
open scoped Topology ENNReal

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private def clampAt (k : ℕ) := intervalTruncation (-(k:ℝ)) (k:ℝ)

private theorem clampAt_lipschitz (k : ℕ) : LipschitzWith 1 (clampAt k) :=
  lipschitzWith_intervalTruncation (by simp)

private theorem clampAt_bound (k : ℕ) (x : ℝ) : ‖clampAt k x‖ ≤ (k:ℝ) := by
  rw [Real.norm_eq_abs, abs_le, clampAt, intervalTruncation_eq_min_max (by simp)]
  exact ⟨le_min (by simp) (le_max_left _ _), min_le_left _ _⟩

private theorem clampAt_deriv (x : ℝ) :
    ∀ᶠ k in atTop, deriv (clampAt k) x = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |x|)] with k hk
  have hx := abs_lt.mp hk
  have he : clampAt k =ᶠ[𝓝 x] id := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [clampAt, intervalTruncation_eq_min_max (by simp), max_eq_right hy.1.le,
      min_eq_right hy.2.le]
    rfl
  exact ((hasDerivAt_id x).congr_of_eventuallyEq he).deriv

private theorem local_graph (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hloc : ∀ K, IsCompact K → K ⊆ Ω → MemLp p 2 (volume.restrict K))
    (hF : MemLp F 2 (volume.restrict Ω))
    (hd : ∀ j, HasWeakDerivativeOn Ω [j] p (fun x => F x j)) :
    IsLocallyWkpOn 1 2 Ω p := by
  intro V hV hk hsub
  have hsub' : V ⊆ Ω := subset_closure.trans hsub
  have hp : MemLp p 2 (volume.restrict V) :=
    (hloc _ hk hsub).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hg := hF.mono_measure (Measure.restrict_mono hsub' le_rfl)
  obtain ⟨u,hu,_⟩ := exists_of_weakGradient hp hg
    (fun j => (hd j).mono hV.measurableSet hsub')
  exact ⟨u,hu⟩

private theorem truncate_coefficients (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hp : AEStronglyMeasurable p (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, MemLp (fun x => deriv (clampAt k) (p x) • F x) 2 (volume.restrict Ω) ∧
      eLpNorm (fun x => deriv (clampAt k) (p x) • F x - F x) 2
        (volume.restrict Ω) < ENNReal.ofReal ε := by
  let V (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) := deriv (clampAt k) (p x) • F x
  have hm (k : ℕ) : AEStronglyMeasurable (V k) (volume.restrict Ω) :=
    ((measurable_deriv (clampAt k)).comp_aemeasurable hp.aemeasurable).aestronglyMeasurable.smul
      hF.aestronglyMeasurable
  have hd (k : ℕ) : ∀ᵐ x ∂volume.restrict Ω, ‖V k x‖ ≤ ‖F x‖ := by
    filter_upwards with x
    unfold V
    rw [norm_smul]
    have h : ‖deriv (clampAt k) (p x)‖ ≤ 1 := by
      simpa only [NNReal.coe_one] using
        norm_deriv_le_of_lipschitz (x₀ := p x) (clampAt_lipschitz k)
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hl : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun k => V k x) atTop (𝓝 (F x)) := by
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [clampAt_deriv (p x)] with k hk
    simp only [V, hk, one_smul]
  have ht := tendsto_Lp_of_tendsto_ae_of_ae_norm_le (by norm_num) (by norm_num) hm hF hF hd hl
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨k,hF.of_le (hm k) (hd k),hk⟩

/-- Approximate a locally exact L² field by gradients of globally L²
potentials on a bounded open set. -/
theorem atlas_truncate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (p : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hp : AEStronglyMeasurable p (volume.restrict Ω))
    (hloc : ∀ K, IsCompact K → K ⊆ Ω → MemLp p 2 (volume.restrict K))
    (hF : MemLp F 2 (volume.restrict Ω))
    (hd : ∀ j, HasWeakDerivativeOn Ω [j] p (fun x => F x j))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : EuclideanSpace ℝ (Fin n) → ℝ)
        (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      MemLp q 2 (volume.restrict Ω) ∧ MemLp V 2 (volume.restrict Ω) ∧
      (∀ j, HasWeakDerivativeOn Ω [j] q (fun x => V x j)) ∧
      eLpNorm (fun x => V x - F x) 2 (volume.restrict Ω) < ENNReal.ofReal ε := by
  have hu := local_graph p F hloc hF hd
  obtain ⟨k,hV,hεk⟩ := truncate_coefficients p F hp hF ε hε
  refine ⟨clampAt k ∘ p, fun x => deriv (clampAt k) (p x) • F x, ?_, hV, ?_, hεk⟩
  · have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    exact MemLp.of_bound ((clampAt_lipschitz k).continuous.comp_aestronglyMeasurable hp)
      k (Eventually.of_forall (fun x => clampAt_bound k (p x)))
  · intro j
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      hu.hasWeakDerivativeOn_comp_lipschitz ho (clampAt_lipschitz k) j (hd j)

end LocalizedBoundary
