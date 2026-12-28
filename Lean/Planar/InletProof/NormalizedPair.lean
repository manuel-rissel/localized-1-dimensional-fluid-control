module

public import Planar.InletProof.Normalize
public import Planar.InletProof.GoodLabels

/-! # The normalized gate pair satisfies the inlet conditions -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl
variable {c : Arcs Ω Γ} {p : Densities c} {q φ : ℝ → ℝ}

theorem vorticity_on (h : Saturates p q φ) : OnArcs c φ :=
  ⟨h.2.1,fun y hy => h.2.2.2.1 y (fun he => hy (Or.inl he))⟩

theorem q_on (h : Saturates p q φ) : OnArcs c q := ⟨h.1,h.2.2.1⟩

theorem mixed_on (h : Saturates p q φ) (k : ℝ) : OnArcs c (mixed p q k) :=
  ((flux_on p).scale _).add ((q_on h).scale _)

theorem mixed_flux (h : Saturates p q φ) (k : ℝ) :
    (∫ y, pull c (mixed p q k) y) = 0 := by
  rw [(mixed_on h k).integral]
  simp only [mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [integral_add ((flux_on p).integrable.const_mul _) ((q_on h).integrable.const_mul _),
    integral_const_mul,integral_const_mul,flux_integral,h.2.2.2.2.1]
  simp

theorem trace_formula (h : Saturates p q φ) (k y : ℝ) :
    pull c (k • φ) y = c.L * (k * φ (c.inletPos y)) := by
  by_cases hi : y ∈ Ioo (1:ℝ) 2
  · exact pull_inlet c (k • φ) hi
  have hz := h.2.2.2.1 _ (mt c.inlet_iff.mp hi)
  rw [hz,mul_zero,mul_zero]
  by_cases ho : y ∈ Ioo (3:ℝ) 4
  · have he := h.2.2.2.1 (c.outletPos y) (fun h' => by
      linarith [h'.2,(c.outlet_iff.mpr ho).1,c.gap])
    rw [pull_outlet _ _ ho]
    simp [he]
  exact pull_off _ _ (by simp [hi,ho])

theorem trace_off (h : Saturates p q φ) (k : ℝ) (y : ℝ) (hy : y ∉ Ioo (1:ℝ) 2) :
    pull c (k • φ) y = 0 := by
  rw [trace_formula h,h.2.2.2.1 _ (mt c.inlet_iff.mp hy),mul_zero,mul_zero]

theorem trace_support (h : Saturates p q φ) (N : Normalization p q) :
    tsupport (pull c (N.scale • φ)) = Icc 1 2 := by
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    intro y hy
    exact Ioo_subset_Icc_self (by_contra fun h' => hy (trace_off h _ y h'))
  intro y hy
  have ht : c.inletPos y ∈ tsupport φ := h.2.2.2.2.2.2.2.symm ▸ c.inlet_mem hy
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hc : Continuous (Wall.label c.L) :=
    continuous_const.add (continuous_id.div_const _)
  have hw : Wall.label c.L ⁻¹' V ∈ 𝓝 (c.inletPos y) :=
    hc.continuousAt (by rwa [c.label_inlet])
  obtain ⟨z,hz,hφ⟩ := mem_closure_iff_nhds.mp ht _ hw
  refine ⟨Wall.label c.L z,hz,?_⟩
  have he : c.inletPos (Wall.label c.L z) = z := by
    simp only [Arcs.inletPos,Wall.label,add_sub_cancel_left]
    field_simp [c.pos.ne']
  rw [Function.mem_support,trace_formula h,he]
  exact mul_ne_zero c.pos.ne' (mul_ne_zero N.pos.ne' hφ)

def normalizedSecond (h : Saturates p q φ) (N : Normalization p q) :
    SecondGate (@GatePair.f p.gates) (@GatePair.g p.gates) where
  q := pull c (mixed p q N.scale)
  v := pull c (N.scale • φ)
  r := N.coord
  q_smooth := (mixed_on h _).pull_smooth
  v_smooth := ((vorticity_on h).scale _).pull_smooth
  r_continuous := N.continuous
  r_mem y hy := by
    rw [N.agree hy]
    exact N.range (Or.inl (c.inlet_iff.mpr hy))
  q_in y hy := by
    have he := c.inlet_iff.mpr hy
    rw [pull_inlet _ _ hy,mixed_eq p q _ (Or.inl he),N.agree hy,flux_in p he]
    change c.L * (_ * -p.u _) = -(ratioAt _ _ _ _ * (c.L * p.u _))
    ring
  q_out y hy := by
    have he := c.outlet_iff.mpr hy
    have hr := N.range (Or.inr he)
    have hm := mul_pos (sub_pos.mpr c.length_pos) (p.out_pos _ he)
    rw [pull_outlet _ _ hy,mixed_eq p q _ (Or.inr he),flux_out p he,mul_left_comm]
    exact ⟨mul_pos (zero_lt_one.trans hr.1) hm,
      mul_lt_mul_of_pos_right (by linarith [hr.2]) hm⟩
  q_off _ := pull_off _ _
  v_off := trace_off h _
  v_ne := by
    by_contra! hn
    have he := trace_support h N
    have hv : pull c (N.scale • φ) = 0 := funext hn
    have ht : (1:ℝ) ∈ tsupport (pull c (N.scale • φ)) := he.symm ▸
      (show (1:ℝ) ∈ Icc 1 2 from by constructor <;> norm_num)
    simp [hv] at ht
  q_flux := mixed_flux h _

@[instance_reducible] def normalized (h : Saturates p q φ) (N : Normalization p q) : GatePair :=
  { p.gates with extra := some (normalizedSecond h N) }

theorem normalized_saturating (h : Saturates p q φ) (N : Normalization p q) :
    @Saturating (normalized h N) := ⟨N.injective,trace_support h N⟩

end Planar.InletProof
