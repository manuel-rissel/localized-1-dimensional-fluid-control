module

public import Boundary.ForcedEvolution
public import Mathlib.Topology.UniformSpace.Dini

/-!
# Continuity from the energy of an orthogonal expansion

For each finite set of modes, the squared norm of the omitted tail
is the total energy minus the partial energy. Dini's theorem gives
uniform convergence of the increasing partial energies on the entire
closed time interval. The vector series therefore converges uniformly
there, including at the endpoints.
-/

@[expose] public section
namespace LocalizedBoundary
open Filter Set
open scoped Topology InnerProductSpace

/-- Continuous scalar coefficients and continuous total energy give a
strongly continuous path in the Hilbert space. -/
theorem orthogonal_path {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : Type*} {T : ℝ} (e : ι → H) (he : Orthonormal ℝ e)
    (c : ι → ℝ → ℝ) (hc : ∀ i, ContinuousOn (c i) (Icc 0 T))
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, Tendsto (fun s : Finset ι => ∑ i ∈ s, (c i t)^2)
      atTop (𝓝 (E t))) :
    ∃ z : ℝ → H, ContinuousOn z (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      HasSum (fun i => c i t • e i) (z t) ∧ ‖z t‖^2 = E t := by
  classical
  let P (s : Finset ι) (t : ℝ) := ∑ i ∈ s, c i t • e i
  let Q (s : Finset ι) (t : ℝ) := ∑ i ∈ s, (c i t)^2
  let z (t : ℝ) := ∑' i, c i t • e i
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun s => P s t) atTop (𝓝 (z t)) := by
    have hs : HasSum (fun i => (c i t)^2) (E t) := h t ht
    have hu : Summable (fun i => c i t • e i) :=
      (he.orthogonalFamily.summable_iff_norm_sq_summable (fun i => c i t)).mpr
        (by simpa only [Real.norm_eq_abs,sq_abs] using hs.summable)
    exact hu.hasSum
  have hq (s : Finset ι) (t : ℝ) : ‖P s t‖^2 = Q s t := by
    unfold P
    rw [← real_inner_self_eq_norm_sq, he.inner_sum (fun i => c i t)]
    simp [Q,sq]
  have tail (s : Finset ι) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (z t) (P s t)^2 = E t - Q s t := by
    rw [dist_eq_norm]
    refine tendsto_nhds_unique (((hp t ht).sub_const (P s t)).norm.pow 2) ?_
    refine ((h t ht).sub_const (Q s t)).congr' ?_
    filter_upwards [eventually_ge_atTop s] with r hr
    simpa only [P,Q,Finset.sum_sdiff_eq_sub hr] using (hq (r \ s) t).symm
  have hQ : TendstoUniformlyOn Q E atTop (Icc 0 T) := by
    refine Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc ?_ ?_ hE h
    · exact fun s => continuousOn_finsetSum s fun i _ => (hc i).pow 2
    · exact fun t _ _ _ hsr => Finset.sum_le_sum_of_subset_of_nonneg hsr
        (fun _ _ _ => sq_nonneg _)
  have hP : TendstoUniformlyOn P z atTop (Icc 0 T) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQ (ε^2) (sq_pos_of_pos hε)] with s hs
    intro t ht
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rw [tail s t ht]
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hs t ht)
  refine ⟨z,hP.continuousOn (Eventually.of_forall (fun s => ?_)).frequently,fun t ht => ?_⟩
  · exact continuousOn_finsetSum s fun i _ => (hc i).smul continuousOn_const
  · exact ⟨hp t ht,tendsto_nhds_unique ((hp t ht).norm.pow 2)
      ((h t ht).congr' (Eventually.of_forall fun s => (hq s t).symm))⟩

end LocalizedBoundary
