module

public import Boundary.Statement
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Boundary.Density
import Boundary.PositiveApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import PDE.Analysis.MeasureTheory.DominatedLp

/-!
# Smooth approximation with a bound outside a boundary layer

Choose a smooth majorant of the absolute value of the datum, equal to
the smaller bound outside the doubled layer. Truncate the smooth test
approximations between this majorant and its negative. Writing the
truncation as a difference of two regularized positive parts preserves
the bounds even when the smaller bound vanishes.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial Filter MeasureTheory
open scoped Topology ContDiff

variable {Ω Γ : Set Plane}
local notation "μ" => volume.restrict Ω

private theorem layer_majorant (dom : Domain Ω Γ) {q B ε : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hε : 0 ≤ ε) (z : Scalar Ω)
    (hz : ∀ᵐ x ∂μ, |z x| ≤ B)
    (hout : ∀ᵐ x ∂μ, q < Metric.infDist x (frontier Ω) → |z x| ≤ ε) :
    ∃ R : Plane → ℝ, ContDiff ℝ ∞ R ∧ (∀ x, R x ∈ Icc 0 B) ∧
      (∀ x, 2*q < Metric.infDist x (frontier Ω) → R x ≤ ε) ∧
      ∀ᵐ x ∂μ, |z x| ≤ R x := by
  have hmin := le_min hB hε
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨U,_,he⟩ := dom.arc
    have hΓ := dom.accessible
    rw [he] at hΓ
    refine ⟨fun _ => min B ε,contDiff_const,fun _ => ⟨hmin,min_le_left _ _⟩,
      fun _ _ => min_le_right _ _,?_⟩
    filter_upwards [hz,hout,ae_restrict_mem dom.isOpen.measurableSet] with x hx hy hm
    have hn : x ∉ frontier Ω := fun h => h.2 (dom.isOpen.interior_eq.symm ▸ hm)
    exact le_min hx (hy ((isClosed_frontier.notMem_iff_infDist_pos (hΓ.mono inter_subset_right)).mp hn))
  have hc := Metric.continuous_infDist_pt (frontier Ω)
  obtain ⟨χ,hχ,hr,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_lt hc (continuous_const (y := 2*q))) (isClosed_le hc (continuous_const (y := q)))
    (fun x hx => lt_of_le_of_lt hx (by linarith))
  have hdiff := sub_nonneg.mpr (min_le_left B ε)
  refine ⟨fun x => min B ε + χ x * (B - min B ε),
    contDiff_const.add (hχ.mul contDiff_const),?_,?_,?_⟩
  · intro x
    obtain ⟨hl,hu⟩ := hr (mem_range_self x)
    exact ⟨add_nonneg hmin (mul_nonneg hl hdiff),
      by linarith [mul_le_mul_of_nonneg_right hu hdiff]⟩
  · intro x hx
    have hzero : χ x = 0 := Function.notMem_support.mp (by rw [hs]; exact not_lt.mpr hx.le)
    simpa only [hzero,zero_mul,add_zero] using min_le_right B ε
  · filter_upwards [hz,hout] with x hx hy
    rcases le_or_gt (Metric.infDist x (frontier Ω)) q with hd | hd
    · simpa only [(h1 x).mp hd,one_mul,add_sub_cancel] using hx
    · exact (le_min hx (hy hd)).trans
        (le_add_of_nonneg_right (mul_nonneg (hr (mem_range_self x)).1 hdiff))

private theorem positiveApprox_along {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => positiveApprox n (u n)) atTop (𝓝 (max x 0)) := by
  apply (positiveApprox_tendsto x).congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => dist x (u n)) atTop (𝓝 0) from
      by simpa using (tendsto_const_nhds (x := x)).dist hu) (fun _ => dist_nonneg) ?_
  intro n
  simpa using (positiveApprox_lipschitz n).dist_le_mul x (u n)

private def clampLayer (n : ℕ) (r u : ℝ) :=
  positiveApprox n (u+r) - positiveApprox n (u-r) - r

private theorem clampLayer_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    |clampLayer n r u| ≤ r := by
  have hm := monotone_of_deriv_nonneg ((positiveApprox_smooth n).differentiable (by simp))
    (fun x => (positiveApprox_deriv n x).1)
  have h := (positiveApprox_lipschitz n).dist_le_mul (u+r) (u-r)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (show 0 ≤ u+r-(u-r) by linarith)] at h
  norm_num at h
  rw [clampLayer,abs_le]
  constructor
  · linarith [hm (show u-r ≤ u+r by linarith)]
  · linarith [(abs_le.mp h).2]

private theorem clampLayer_tendsto {r x : ℝ} {u : ℕ → ℝ}
    (hx : |x| ≤ r) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => clampLayer n r (u n)) atTop (𝓝 x) := by
  have h := ((positiveApprox_along (hu.add_const r)).sub
    (positiveApprox_along (hu.sub_const r))).sub_const r
  rw [max_eq_left (by linarith [(abs_le.mp hx).1] : 0 ≤ x+r),
    max_eq_right (sub_nonpos.mpr (abs_le.mp hx).2),sub_zero,add_sub_cancel_right] at h
  exact h

private theorem smooth_ae (ho : IsOpen Ω) (z : Scalar Ω) :
    ∃ g : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (z x)) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (testSpace_dense ho z)
  choose p hp using hv
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨fun n => representative Ω (p (j n)),fun n => (representative_represents _).1,?_⟩
  filter_upwards [hj,ae_all_iff.mpr (fun n => (representative_represents (p n)).2.2.2)]
    with x hx he
  apply hx.congr
  intro n
  rw [← hp (j n)]
  exact (he (j n)).symm

theorem layer_approx (dom : Domain Ω Γ) {q B ε : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hε : 0 ≤ ε) (z : Scalar Ω)
    (hz : ∀ᵐ x ∂μ, |z x| ≤ B)
    (hout : ∀ᵐ x ∂μ, q < Metric.infDist x (frontier Ω) → |z x| ≤ ε) :
    ∃ (f : ℕ → Plane → ℝ) (w : ℕ → Scalar Ω), Tendsto w atTop (𝓝 z) ∧
      ∀ n, ContDiff ℝ ∞ (f n) ∧ ⇑(w n) =ᵐ[μ] f n ∧
        (∀ x ∈ Ω, |f n x| ≤ B) ∧
        (∀ x ∈ Ω, 2*q < Metric.infDist x (frontier Ω) → |f n x| ≤ ε) := by
  obtain ⟨R,hR,hB',hε',hRz⟩ := layer_majorant dom hq hB hε z hz hout
  obtain ⟨g,hg,hgz⟩ := smooth_ae dom.isOpen z
  let f := fun n x => clampLayer n (R x) (g n x)
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (((positiveApprox_smooth n).comp ((hg n).add hR)).sub
      ((positiveApprox_smooth n).comp ((hg n).sub hR))).sub hR
  have hbound (n : ℕ) (x : Plane) : |f n x| ≤ R x := clampLayer_bound n (hB' x).1 _
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  have hm (n : ℕ) : MemLp (f n) 2 μ := by
    apply MemLp.of_bound (hf n).continuous.aestronglyMeasurable B
    filter_upwards with x using (hbound n x).trans (hB' x).2
  refine ⟨f,fun n => (hm n).toLp _,?_,fun n => ⟨hf n,(hm n).coeFn_toLp,
    fun x _ => (hbound n x).trans (hB' x).2,fun x _ hx => (hbound n x).trans (hε' x hx)⟩⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_Lp_of_tendsto_ae_of_ae_norm_le (by norm_num) (by norm_num)
    (fun n => Lp.aestronglyMeasurable _) (Lp.memLp z) (memLp_const B) ?_ ?_
  · intro n
    filter_upwards [(hm n).coeFn_toLp] with x hx
    rw [hx]
    exact ((hbound n x).trans (hB' x).2).trans (le_abs_self _)
  · filter_upwards [ae_all_iff.mpr (fun n => (hm n).coeFn_toLp),hRz,hgz] with x he hx ht
    exact (clampLayer_tendsto hx ht).congr (fun n => (he n).symm)

end LocalizedBoundary
