module
public import SingleControl.ConeSignals

/-! # What pulses generate on an inlet -/

@[expose] public noncomputable section
namespace SingleControl.Cone
open Set MeasureTheory Filter Topology SingleControl.Pulse
open Planar.ArcControl LocalizedBoundary.Spatial
open scoped ENNReal
set_option maxHeartbeats 800000

namespace Inlet
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} (p : Densities c)
  {φ : ℝ → ℝ} (hφ : SingleControl.Inlet.Trace c φ)

/-- The two physical arclength intervals, with their original lengths. -/
def ds (c : Arcs Ω Γ) : Measure ℝ := volume.restrict (region c)

instance finite_ds (c : Arcs Ω Γ) : IsFiniteMeasure (ds c) := by
  apply isFiniteMeasure_restrict.mpr
  exact ((measure_mono (show region c ⊆ Icc 0 c.L ∪ Icc c.d c.e from
    union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans_lt
    (isCompact_Icc.union isCompact_Icc).measure_lt_top).ne

def directions (p : Densities c) (φ : ℝ → ℝ) := boundary (ds c) (p.v - p.u) φ

theorem flux_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ y ∂ds c, |(p.v - p.u) y| ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.union isCompact_Icc).exists_bound_of_continuousOn
    ((p.smooth_v.continuous.sub p.smooth_u.continuous).continuousOn
      (s := Icc 0 c.L ∪ Icc c.d c.e))
  refine ⟨max R 0,le_max_right _ _,?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (region c) from measurableSet_Ioo.union measurableSet_Ioo)] with y hy
  exact (hR _ (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy)).trans
    (le_max_left _ _)

include hφ

theorem trace_Lp : MemLp φ 2 (ds c) := by
  have hs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (K := Icc 0 c.L) isCompact_Icc fun y hy => Ioo_subset_Icc_self
      (by_contra fun h => hy (hφ.off y h))
  exact (hφ.smooth.continuous.memLp_of_hasCompactSupport hs).restrict _

theorem flux_inlet {y : ℝ} (hy : φ y ≠ 0) :
    (p.v - p.u) y = -p.u y ∧ 0 < p.u y := by
  have hi : y ∈ Ioo 0 c.L := by_contra fun h => hy (hφ.off y h)
  have hv := p.out_off y (fun h => by linarith [hi.2,h.1,c.gap])
  exact ⟨by simp only [Pi.sub_apply,hv,zero_sub],p.in_pos y hi⟩

/-- The entire correction cone on the inlet, including a possibly
sign-changing vorticity profile. No unique-maximum hypothesis is used. -/
theorem mem (u : Lp ℝ 2 (ds c)) :
    u ∈ (directions p φ).carrier ↔
    ∃ C : ℝ → ℝ, Measurable C ∧ (∀ r, 0 ≤ C r) ∧
      ⇑u =ᵐ[ds c] fun y => φ y * C (p.u y) := by
  let q := p.v - p.u
  have hm : Measurable q := p.smooth_v.continuous.measurable.sub p.smooth_u.continuous.measurable
  have hw := hφ.smooth.continuous.measurable
  obtain ⟨R,hR,hb⟩ := flux_bound p
  rw [directions,mem_iff hw (trace_Lp hφ) hm hR hb]
  constructor
  · rintro ⟨H,hH,he⟩
    let C (r : ℝ) := max (H (-r)) 0
    have hmC : Measurable C :=
      ((Lp.stronglyMeasurable H).measurable.comp measurable_id.neg).max measurable_const
    refine ⟨C,hmC,fun _ => le_max_right _ _,?_⟩
    have hh : ⇑H =ᵐ[weighted (ds c) q φ] fun r => if r < 0 then C (-r) else H r := by
      filter_upwards [hH] with r hr
      split_ifs with h
      · have hp : 0 ≤ H r := by
          by_contra! hn
          exact (mul_pos_of_neg_of_neg h hn).not_ge hr.1
        simp only [C,neg_neg,max_eq_left hp]
      · rfl
    filter_upwards [he,weighted_congr hw hm hh] with y h₁ h₂
    by_cases hz : φ y = 0
    · simp [h₁,hz]
    obtain ⟨hf,hp⟩ := flux_inlet p hφ hz
    change q y = _ at hf
    rw [h₁,h₂,hf,ite_eq_left (neg_lt_zero.mpr hp),neg_neg]
  · rintro ⟨C,hC,hp,he⟩
    let H (r : ℝ) := if r < 0 then C (-r) else 0
    have hmH : Measurable H :=
      Measurable.ite measurableSet_Iio (hC.comp measurable_id.neg) measurable_const
    have hh : ⇑u =ᵐ[ds c] fun y => φ y * H (q y) := by
      filter_upwards [he] with y h
      by_cases hz : φ y = 0
      · simp [h,hz]
      obtain ⟨hf,hpos⟩ := flux_inlet p hφ hz
      change q y = _ at hf
      simp only [h,H,hf,ite_eq_left (neg_lt_zero.mpr hpos),neg_neg]
    have hi := (memLp_weighted hw hm hmH).mp (MemLp.ae_eq hh (Lp.memLp u))
    refine ⟨hi.toLp H,?_,hh.trans (weighted_congr hw hm hi.coeFn_toLp.symm)⟩
    filter_upwards [hi.coeFn_toLp] with r hr
    rw [hr]
    by_cases h : r < 0
    · simp only [H,ite_eq_left h]
      exact ⟨mul_nonpos_of_nonpos_of_nonneg h.le (hp _),fun he => False.elim (h.ne he)⟩
    · simp [H,h]


end Inlet
end SingleControl.Cone
