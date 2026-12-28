module

public import Planar.InletProof.Profiles

/-! # Change of variables for smooth data on disjoint arcs -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl
variable {c : Arcs Ω Γ} {q r : ℝ → ℝ}

theorem OnArcs.add (hq : OnArcs c q) (hr : OnArcs c r) : OnArcs c (q+r) :=
  ⟨hq.1.add hr.1,fun z hz => by simp [hq.2 z hz,hr.2 z hz]⟩

theorem OnArcs.scale (hq : OnArcs c q) (a : ℝ) : OnArcs c (a • q) :=
  ⟨hq.1.const_smul a,fun z hz => by simp [hq.2 z hz]⟩

theorem OnArcs.integrable (hq : OnArcs c q) : Integrable q :=
  hq.1.continuous.integrable_of_hasCompactSupport hq.compact

theorem OnArcs.integral (hq : OnArcs c q) : (∫ y, pull c q y) = ∫ z, q z := by
  have hc : HasCompactSupport (inletPart c q) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := c.L))
      (fun x hx => Ioo_subset_Icc_self (by_contra fun h => hx (indicator_of_notMem h q)))
  have hc' : HasCompactSupport (outletPart c q) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c.d) (b := c.e))
      (fun x hx => Ioo_subset_Icc_self (by_contra fun h => hx (indicator_of_notMem h q)))
  have hi : Integrable (fun y => c.L * inletPart c q (c.inletPos y)) := by
    have hk : HasCompactSupport (fun y => inletPart c q (c.inletPos y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (1:ℝ)) (b := 2)) ?_
      intro y hy
      exact Ioo_subset_Icc_self (c.inlet_iff.mp
        (by_contra fun h => hy (indicator_of_notMem h q)))
    exact ((hq.inlet_smooth.continuous.comp c.inlet_smooth.continuous).integrable_of_hasCompactSupport hk).const_mul _
  have ho : Integrable (fun y => (c.e-c.d) * outletPart c q (c.outletPos y)) := by
    have hk : HasCompactSupport (fun y => outletPart c q (c.outletPos y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (3:ℝ)) (b := 4)) ?_
      intro y hy
      exact Ioo_subset_Icc_self (c.outlet_iff.mp
        (by_contra fun h => hy (indicator_of_notMem h q)))
    exact ((hq.outlet_smooth.continuous.comp c.outlet_smooth.continuous).integrable_of_hasCompactSupport hk).const_mul _
  have h₁ : (∫ y, c.L * inletPart c q (c.inletPos y)) = ∫ z, inletPart c q z := by
    simpa only [Arcs.inletPos,zero_add] using Densities.integral_affine (inletPart c q) 0 1 c.pos
  have h₂ : (∫ y, (c.e-c.d) * outletPart c q (c.outletPos y)) = ∫ z, outletPart c q z :=
    Densities.integral_affine _ c.d 3 (sub_pos.mpr c.length_pos)
  refine (integral_add hi ho).trans ?_
  rw [h₁,h₂,← integral_add (hq.inlet_smooth.continuous.integrable_of_hasCompactSupport hc)
    (hq.outlet_smooth.continuous.integrable_of_hasCompactSupport hc')]
  exact integral_congr_ae (Eventually.of_forall hq.parts)

/-- The weight only has to agree in the two coordinate systems where the
corresponding trace can be nonzero. -/
theorem OnArcs.weighted (hq : OnArcs c q) (w v : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (hi : ∀ y ∈ Ioo (1:ℝ) 2, v y = w (c.inletPos y))
    (ho : ∀ y ∈ Ioo (3:ℝ) 4, v y = w (c.outletPos y) ∨ q (c.outletPos y) = 0) :
    (∫ y in Ioo (0:ℝ) 5, v y * pull c q y) = ∫ z in ArcControl.region c, w z * q z := by
  have hm : OnArcs c (fun z => w z * q z) :=
    ⟨hw.mul hq.1,fun z hz => mul_eq_zero_of_right _ (hq.2 z hz)⟩
  have he (y : ℝ) : v y * pull c q y = pull c (fun z => w z * q z) y := by
    by_cases h₁ : y ∈ Ioo (1:ℝ) 2
    · rw [pull_inlet _ _ h₁,pull_inlet _ _ h₁,hi y h₁]; ring
    by_cases h₂ : y ∈ Ioo (3:ℝ) 4
    · rw [pull_outlet _ _ h₂,pull_outlet _ _ h₂]
      rcases ho y h₂ with h|h <;> rw [h] <;> ring
    have hn : y ∉ Ioo (1:ℝ) 2 ∪ Ioo (3:ℝ) 4 := by simp [h₁,h₂]
    rw [pull_off _ _ hn,pull_off _ _ hn,mul_zero]
  simp_rw [he]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,hm.integral,
    setIntegral_eq_integral_of_forall_compl_eq_zero hm.2]
  intro y hy
  apply pull_off
  rintro (h|h) <;> exact hy (by constructor <;> linarith [h.1,h.2])

end Planar.InletProof
