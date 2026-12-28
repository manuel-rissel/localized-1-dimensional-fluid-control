module

public import Boundary.ScalarContinuity
public import Boundary.Balance

/-!
# The scalar weak equation from integrated modes

Expand a test and its gradient with the same coefficients. Passing to the
limit in the two Hilbert space pairings gives the weak increment formula.
-/

@[expose] public section
namespace LocalizedBoundary
open Spatial Set Filter MeasureTheory
open scoped Topology InnerProductSpace
variable {Ω : Set Plane} {T : ℝ}

theorem weakFlux_of_modes (m : DirichletModes Ω) (z : ℝ → Scalar Ω) (A : ℝ → H Ω)
    (ha : MemLp A 2 (volume.restrict (Icc 0 T)))
    (hm : ∀ t ∈ Icc 0 T, ∀ i, ⟪m.e i,z t⟫_ℝ =
      ⟪m.e i,z 0⟫_ℝ + ∫ r in (0:ℝ)..t, ⟪m.G i,A r⟫_ℝ) :
    WeakFlux T z A := by
  intro q t ht
  have hi : IntervalIntegrable A volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((ha.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2)))
  have he (i : m.ι) :
      ⟪m.e i,z t - z 0⟫_ℝ = ⟪m.G i,∫ r in (0:ℝ)..t, A r⟫_ℝ := by
    rw [inner_sub_right,hm t ht,add_sub_cancel_left]
    exact (innerSL ℝ (m.G i)).intervalIntegral_comp_comm hi
  have hq : DirichletGraph q.val (testGrad Ω q) :=
    ⟨fun _ => q,tendsto_const_nhds,tendsto_const_nhds⟩
  have hz : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,q.val⟫_ℝ • m.e i)
      atTop (𝓝 q.val) := m.scalar_expansion q.val
  have hg : Tendsto (fun s : Finset m.ι => ∑ i ∈ s, ⟪m.e i,q.val⟫_ℝ • m.G i)
      atTop (𝓝 (testGrad Ω q)) := m.gradient_series hq
  refine tendsto_nhds_unique (hz.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z t - z 0)))
    ((hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ∫ r in (0:ℝ)..t, A r))).congr ?_)
  intro s
  simp only [sum_inner,real_inner_smul_left,he]

end LocalizedBoundary
