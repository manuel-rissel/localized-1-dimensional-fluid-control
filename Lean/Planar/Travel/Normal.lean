module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.ArcProof
public import Planar.InletProof.Reach
public import Planar.InletProof.OriginalArcs
public import Planar.Inlet

/-! # Normalisation of an arbitrary incoming and outgoing flux -/

@[expose] public noncomputable section
namespace Planar.Travel
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open ArcControl InletProof
variable {c : Arcs Ω Γ} {p : Densities c} {q φ : ℝ → ℝ} {a b t y S : ℝ}
  {dom : Domain Ω Γ} {d : Chart Ω (frontier Ω)}

/-- Physical normal data for the entrance chart. The two open arcs may have different lengths. -/
structure Normal (c : Arcs Ω Γ) (q : ℝ → ℝ) : Prop where
  arcs : OnArcs c q
  negative : ∀ y ∈ Ioo 0 c.L, q y < 0
  positive : ∀ y ∈ Ioo c.d c.e, 0 < q y
  balanced : (∫ t, q t) = 0

theorem Normal.as_flux (h : Normal c q) :
    ∃ (p : Densities c) (a : ℝ), 0 < a ∧ q = a • flux p := by
  let u := -inletPart c q
  let v := outletPart c q
  have hu : ContDiff ℝ ∞ u := h.arcs.inlet_smooth.neg
  have hv : ContDiff ℝ ∞ v := h.arcs.outlet_smooth
  have hi : Integrable u := (h.arcs.integrable.indicator measurableSet_Ioo).neg
  have ho : Integrable v := h.arcs.integrable.indicator measurableSet_Ioo
  have hup (y : ℝ) (hy : y ∈ Ioo 0 c.L) : 0 < u y := by
    simpa [u,inletPart,hy] using h.negative y hy
  have hvp (y : ℝ) (hy : y ∈ Ioo c.d c.e) : 0 < v y := by
    simpa [v,outletPart,hy] using h.positive y hy
  have hu0 (y : ℝ) (hy : y ∉ Ioo 0 c.L) : u y = 0 := by simp [u,inletPart,hy]
  have hv0 (y : ℝ) (hy : y ∉ Ioo c.d c.e) : v y = 0 := by simp [v,outletPart,hy]
  let m := ∫ y, u y
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr c.pos
  have hm : 0 < m := by
    apply integral_pos_of_integrable_nonneg_nonzero hu.continuous hi _ (hup z hz).ne'
    intro y
    by_cases h' : y ∈ Ioo 0 c.L
    · exact (hup y h').le
    · exact (hu0 y h').ge
  have he (y : ℝ) : v y - u y = q y := by
    rw [← h.arcs.parts y]
    simp [u,v,add_comm]
  have hm' : (∫ y, v y) = m := sub_eq_zero.mp (by
    unfold m
    rw [← integral_sub ho hi]
    simp_rw [he]
    exact h.balanced)
  let p : Densities c := {
    u := fun y => u y / m
    v := fun y => v y / m
    smooth_u := hu.div_const m
    smooth_v := hv.div_const m
    in_pos := fun y hy => div_pos (hup y hy) hm
    out_pos := fun y hy => div_pos (hvp y hy) hm
    in_off := fun y hy => by rw [hu0 _ hy,zero_div]
    out_off := fun y hy => by rw [hv0 _ hy,zero_div]
    mass_u := by rw [integral_div]; exact div_self hm.ne'
    mass_v := by rw [integral_div,hm',div_self hm.ne'] }
  refine ⟨p,m,hm,?_⟩
  funext y
  change q y = m * (v y / m - u y / m)
  rw [← sub_div,he,mul_div_cancel₀ _ hm.ne']

theorem normal_flux (p : Densities c) : Normal c (flux p) := by
  refine ⟨flux_on p,?_,?_,flux_integral p⟩
  · intro y hy
    rw [flux_in p hy]
    exact neg_lt_zero.mpr (p.in_pos _ hy)
  · intro y hy
    rw [flux_out p hy]
    exact p.out_pos _ hy

/-- The same construction applies to the mean and the reversed fields. -/
theorem normal_shift (p : Densities c) (hq : OnArcs c q) (hz : (∫ y, q y) = 0)
    (ha : ∀ y ∈ ArcControl.region c, |a * (q y / flux p y)| ≤ 1/2) :
    Normal c (flux p + a • q) := by
  have he (y : ℝ) (hy : y ∈ ArcControl.region c) :
      (flux p + a • q) y = (1 + a * (q y / flux p y)) * flux p y := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,one_mul,mul_assoc a,
      div_mul_cancel₀ _ (flux_ne p hy)]
  have hp (y : ℝ) (hy : y ∈ ArcControl.region c) : 0 < 1 + a * (q y / flux p y) := by
    linarith [(abs_le.mp (ha y hy)).1]
  refine ⟨(flux_on p).add (hq.scale a),?_,?_,?_⟩
  · intro y hy
    rw [he y (Or.inl hy)]
    exact mul_neg_of_pos_of_neg (hp y (.inl hy)) ((normal_flux p).negative y hy)
  · intro y hy
    rw [he y (Or.inr hy)]
    exact mul_pos (hp y (.inr hy)) ((normal_flux p).positive y hy)
  · change (∫ y, flux p y + (a • q) y) = 0
    rw [integral_add (flux_on p).integrable (hq.scale a).integrable,flux_integral]
    simp only [Pi.smul_apply,integral_smul,hz,smul_zero,add_zero]

end Planar.Travel
