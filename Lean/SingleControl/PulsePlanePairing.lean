module

public import SingleControl.PulseVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# First moment of a passive pulse on the whole planar region

After comparison at the midpoint of a tubular chart the Cartesian maximum
principle bounds the remaining core. Its contribution to the first-order
pairing vanishes. Combining the two regions gives the single-pulse formula
in physical variables.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ B : ℝ} {A E : Set Plane} {ξ : Plane → ℝ} {f : Frame L}
  {Y : Plane → Plane} {a b : ℝ → ℝ}

private lemma rapid (hδ : 0 < δ) :
    Tendsto (fun ρ : ℝ => exp (-(δ/ρ)) / ρ^2) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ρ : ℝ => δ/ρ) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).div_const (δ^2)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  simp only [Function.comp_apply]
  field_simp

namespace Tube
variable (T : Tube f A E δ) (w : ℝ → Flow) (endTime : ℝ → ℝ)
include T

theorem core_limit (hξ : Continuous ξ)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hB : 0 ≤ B) (ha : ∀ s, |a s| ≤ B)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |b t| ≤ B)
    (hab : ∀ s, ∀ t ∈ Icc (0:ℝ) 1, |a s * b t| ≤ B)
    (h : ∀ s, ∀ d ∈ Icc 0 (2*δ), f.total Y s d ≤ B)
    (hw : ∀ ρ ∈ Ioo 0 δ, ClassicalFlow A Y b (endTime ρ) ρ (w ρ))
    (hdata : ∀ ρ ∈ Ioo 0 δ, BoundaryData f (w ρ) a b (endTime ρ) ρ) :
    Tendsto (fun ρ => (∫ x in E, w ρ (endTime ρ) x * ξ x) / ρ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := T.core.exists_bound_of_continuousOn hξ.continuousOn
  let C := 2*(B+B^2)*exp (B+B^2+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hl := (rapid T.depth).const_mul (C*M*volume.real E)
  rw [mul_zero] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [Ioo_mem_nhdsGT T.depth] with ρ hρ
  have hρ' := hρ.1
  rw [norm_div,Real.norm_eq_abs ρ,abs_of_pos hρ']
  have hbound : ‖∫ x in E, w ρ (endTime ρ) x * ξ x‖ ≤
      (C * exp (-(δ/ρ)) / ρ * M) * volume.real E := by
    refine norm_setIntegral_le_of_norm_le_const T.core.measure_lt_top ?_
    intro x hx
    rw [norm_mul,Real.norm_eq_abs (w _ _ _)]
    have ht : endTime ρ ∈ Icc (endTime ρ - ρ^2) (endTime ρ) :=
      ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩
    exact mul_le_mul (T.core_bound (hw ρ hρ) (hdata ρ hρ) hρ hB ha hb hab hY h ht hx)
      (hM _ hx) (norm_nonneg _) (by positivity)
  exact (div_le_div_of_nonneg_right hbound hρ'.le).trans_eq (by field_simp)

theorem split_integral (hρ : ρ ∈ Ioo 0 δ)
    (hp : ClassicalFlow A Y b (endTime ρ) ρ (w ρ)) (hξ : Continuous ξ) :
    (∫ x in interior A, w ρ (endTime ρ) x * ξ x) =
    (∫ s in Ico (0:ℝ) L, ∫ d in Ioi (0:ℝ),
      stopProfile (fun r => f.pull (w r)) endTime δ ρ s d * f.test ξ δ s d) +
    (∫ x in E, w ρ (endTime ρ) x * ξ x) := by
  have hsub : f.map '' strip L δ ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [T.part]
    exact subset_union_left
  have hc : ContinuousOn (w ρ (endTime ρ)) A :=
    hp.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,hx⟩)
  have hi : IntegrableOn (fun x => w ρ (endTime ρ) x * ξ x) A :=
    (hc.mul hξ.continuousOn).integrableOn_compact (μ := volume) T.compact
  rw [T.part,setIntegral_union T.disjoint T.core.measurableSet
    (hi.mono_set hsub) (hi.mono_set T.core_subset),T.volume_formula _ hi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (0:ℝ) δ ⊆ Ioi 0 from fun d h => h.1) ?_,integral_Ioc_eq_integral_Ioo]
  · refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro d hd
    simp only [stopProfile,hρ,Ioo_subset_Ioc_self hd,and_self,ite_true,
      Frame.pull,Frame.test,min_eq_left hd.2.le,Frame.trace]
    ring
  · intro d hd
    simp [stopProfile,hd.2]

/-- The ordinary pulse moment in Cartesian coordinates. The field Y includes
the fixed amplitude, as does the trace a. The packet is any classical solution
from rest on a slot of length ρ², with the stated wall data. -/
theorem pairing (p : Profiles b a (f.flux Y) L)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hwξ : ∀ x ∈ frontier A, ξ x = 0)
    (hw : ∀ ρ ∈ Ioo 0 δ, ClassicalFlow A Y b (endTime ρ) ρ (w ρ))
    (hdata : ∀ ρ ∈ Ioo 0 δ, BoundaryData f (w ρ) a b (endTime ρ) ρ) :
    Tendsto (fun ρ => (∫ x in interior A, w ρ (endTime ρ) x * ξ x) / ρ)
      (𝓝[>] 0) (𝓝 (-(∫ s in Ico (0:ℝ) L, a s * p.shape.M (f.flux Y s) * f.normal ξ s))) := by
  obtain ⟨B,hB,ha,hb,hab,h⟩ := f.common_bound T.depth hY T.regular p
  obtain ⟨M,_,ht⟩ := f.wall_test T.depth hξ
    (fun s => hwξ _ (by rw [T.wall]; exact mem_range_self _))
  have hslot (ρ : ℝ) (hρ : ρ ∈ Ioo 0 δ) :=
    T.slot (hw ρ hρ) (hdata ρ hρ) hρ.1 hB hab hY h
  have hl := p.physical_pairing (μ := volume.restrict (Ico (0:ℝ) L)) T.depth T.small hB ha hb
    ht (fun ρ => f.pull (w ρ)) endTime hslot
  have hc := T.core_limit w endTime hξ.continuous hY hB ha hb hab h hw hdata
  have hsum := hl.add hc
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT T.depth] with ρ hρ
  rw [T.split_integral w endTime hρ (hw _ hρ) hξ.continuous,add_div]

end Tube
end SingleControl.Pulse.Cartesian
