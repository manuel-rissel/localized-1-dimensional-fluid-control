module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusData.Approximation

/-! # Simultaneous perturbations of the initial velocity and the force -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusData

open FlowAnalysis Set Filter MeasureTheory ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev PhysicalForcedReference PhysicalObservations EnergyApproximation
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {m j k : ℕ} {ν b T : ℝ} {x : L2} {f u : ℝ → L2}
  {y : ℕ → L2} {g v : ℕ → ℝ → L2} {δ : ℕ → ℝ}

private theorem twice_sum {a c : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => 2 * (a n + c n)) atTop (𝓝 0) := by
  simpa only [add_zero, mul_zero] using (ha.add hc).const_mul 2

/-- Transfer stable convergence of a diagonal sequence of smooth paths
to the prescribed solutions. All differences here have genuine Sobolev
representatives, including at each time in the closed interval. -/
theorem stable_transfer {w : ℕ → ℝ → L2}
    (hu : StrongOn j b T u) (hv : ∀ n, StrongOn j b T (v n))
    (hw : ∀ n, StrongOn j b T (w n)) (hs : Stable j b T w u)
    (hδ : Tendsto δ atTop (𝓝 0))
    (ha : ∀ n, ∀ t ∈ Icc b T, hsNorm j (w n t - v n t) < δ n)
    (hc : ∀ n, (∫ t in Icc b T, hsNorm (j+1) (w n t - v n t) ^ 2) < δ n) :
    Stable j b T v u := by
  constructor
  · intro ε hε
    filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hε)), hs.1 _ (half_pos hε)]
      with n hn hn' t ht
    exact (hs_triangle ((hv n).mem ht) ((hw n).mem ht) (hu.mem ht)).trans_lt
      ((add_lt_add ((ha n t ht).trans hn) (hn' t ht)).trans_eq (add_halves ε))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (twice_sum hδ hs.2)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro n
    exact (integral_triangle (hv n).square (hw n).square hu.square).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc n).le le_rfl) zero_le_two)

/-- At index n, approximate both inputs and both output norms with error
less than δ n. The resulting smooth references converge in the input
norms to the limiting physical data. -/
theorem diagonal_inputs (hk : MemHs k x) (hf : MemL2Hs (m-1) T f)
    (hy : ∀ n, MemHs k (y n)) (hg : ∀ n, MemL2Hs (m-1) T (g n))
    (hyx : Tendsto (fun n => hsNorm k (y n - x)) atTop (𝓝 0))
    (hgf : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (g n t - f t) ^ 2) atTop (𝓝 0))
    (w : ℕ → Reference (ν / period^2) T) (hδ : Tendsto δ atTop (𝓝 0))
    (ha : ∀ n, hsNorm k (velocity (w n) 0 - y n) < δ n)
    (hc : ∀ n, (∫ t in Icc 0 T, hsNorm (m-1) (drive (w n) t - g n t) ^ 2) < δ n) :
    Tendsto (fun n => hsNorm k (velocity (w n) 0 - x)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ t in Icc 0 T, hsNorm (m-1) (drive (w n) t - f t) ^ 2)
      atTop (𝓝 0) := by
  constructor
  · have h := hδ.add hyx
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => hs_nonneg _ _) ?_
    intro n
    exact (hs_triangle' (mem_physical k ((w n).state 0)) (hy n) hk).trans
      (add_le_add (ha n).le le_rfl)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (twice_sum hδ hgf)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro n
    exact (integral_triangle' (μ := volume.restrict (Icc 0 T)) (j := m-1)
      (u := drive (w n)) (v := g n) (w := f) (drive_mem _ _) (hg n) hf).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hc n).le le_rfl) zero_le_two)

/-- Continuous dependence for arbitrary (possibly nonsmooth) sequences.
The comparison is with the specified solution at every index, both
in the uniform norm and in the integrated norm. -/
theorem data_stability (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hstart : 0 < b ∨ k = j) (hk : MemHs k x) (hd : Data m T x f)
    (hu : Solution ν T x f u)
    (hD : ∀ n, Data m T (y n) (g n)) (hv : ∀ n, Solution ν T (y n) (g n) (v n))
    (hy : ∀ n, MemHs k (y n)) (hyx : Tendsto (fun n => hsNorm k (y n - x)) atTop (𝓝 0))
    (hgf : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (g n t - f t) ^ 2) atTop (𝓝 0)) :
    Stable j b T v u := by
  obtain ⟨d, _, hpos, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsel (n : ℕ) := select_reference hj hν hT hb hstart (hy n) (hD n) (hv n) (hpos n)
  choose w hw using fun n => (hsel n).2
  obtain ⟨ha, hc⟩ := diagonal_inputs hk hd.2.1 hy (fun n => (hD n).2.1) hyx hgf w hlim
    (fun n => (hw n).1) (fun n => (hw n).2.1)
  obtain ⟨hs, hws⟩ := reference_limit hj hν hT hb hstart hk hd.2.1 hu w ha hc
  exact stable_transfer hs (fun n => (hsel n).1) (fun n => reference_strong j hb.1 (w n))
    hws hlim (fun n => (hw n).2.2.1) (fun n => (hw n).2.2.2)

/-- Energy convergence of the initial values suffices at every positive
delay, and at order zero on the entire interval. -/
theorem energy_data_stability (hj : j ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hstart : 0 < b ∨ 0 = j) (hd : Data m T x f) (hu : Solution ν T x f u)
    (hD : ∀ n, Data m T (y n) (g n)) (hv : ∀ n, Solution ν T (y n) (g n) (v n))
    (hy : Tendsto y atTop (𝓝 x))
    (hgf : Tendsto (fun n => ∫ t in Icc 0 T,
      hsNorm (m-1) (g n t - f t) ^ 2) atTop (𝓝 0)) :
    Stable j b T v u := by
  refine data_stability hj hν hT hb hstart (SobolevNorm.memHs_zero x) hd hu hD hv
    (fun n => SobolevNorm.memHs_zero (y n)) ?_ hgf
  simpa only [SobolevNorm.hsNorm_zero, ordinaryL2Norm, mul_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hy).const_mul period

end Planar.Extras.TorusData
