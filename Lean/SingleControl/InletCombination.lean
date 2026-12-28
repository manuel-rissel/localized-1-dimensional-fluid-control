module
public import SingleControl.InletExceptional
public import Planar.InletProof.Normalize

/-! # Normalizing a fixed combination of two boundary profiles -/
@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set MeasureTheory Planar.ArcControl Planar.InletProof LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {q φ : ℝ → ℝ}

/-- Positive pair after dividing by the common signed mass. -/
private theorem positive_flux (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hi : ∀ y ∈ Ioo 0 c.L, q y < 0) (ho : ∀ y ∈ Ioo c.d c.e, 0 < q y) :
    ∃ (m : ℝ) (r : Densities c), m ≠ 0 ∧ ∀ y, flux r y = q y / m := by
  let f := fun y => -inletPart c q y
  let g := outletPart c q
  have fi : Integrable f := (hq.integrable.indicator measurableSet_Ioo).neg
  have gi : Integrable g := hq.integrable.indicator measurableSet_Ioo
  have hf (y : ℝ) (hy : y ∈ Ioo 0 c.L) : 0 < f y := by
    simpa [f,inletPart,hy] using hi y hy
  have hg (y : ℝ) (hy : y ∈ Ioo c.d c.e) : 0 < g y := by
    simpa [g,outletPart,hy] using ho y hy
  have hf' (y : ℝ) (hy : y ∉ Ioo 0 c.L) : f y = 0 := by simp [f,inletPart,hy]
  have hg' (y : ℝ) (hy : y ∉ Ioo c.d c.e) : g y = 0 := indicator_of_notMem hy _
  have he : (fun z => g z - f z) = q := by
    funext z
    simpa [g,f,add_comm] using hq.parts z
  let m := ∫ y, f y
  have hmi : 0 < m := by
    have hn : 0 ≤ f := fun y => by
      by_cases hy : y ∈ Ioo 0 c.L
      · exact (hf y hy).le
      · exact (hf' y hy).ge
    apply (integral_pos_iff_support_of_nonneg hn fi).mpr
    exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr c.pos))
      (measure_mono (fun y hy => (hf y hy).ne'))
  have hmo : (∫ y, g y) = m := by
    apply sub_eq_zero.mp
    unfold m
    rw [← integral_sub gi fi, he, hz]
  let r : Densities c := {
    u := fun y => f y / m
    v := fun y => g y / m
    smooth_u := hq.inlet_smooth.neg.div_const _
    smooth_v := hq.outlet_smooth.div_const _
    in_pos := fun y hy => div_pos (hf y hy) hmi
    out_pos := fun y hy => div_pos (hg y hy) hmi
    in_off := fun y hy => by rw [hf' y hy,zero_div]
    out_off := fun y hy => by rw [hg' y hy,zero_div]
    mass_u := by rw [integral_div,div_self hmi.ne']
    mass_v := by rw [integral_div,hmo,div_self hmi.ne'] }
  refine ⟨m,r,hmi.ne',fun y => ?_⟩
  change g y / m - f y / m = q y / m
  rw [← sub_div,congrFun he y]

def Admissible (p : Densities c) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ region c, 0 < t + q x / flux p x) ∨
  (∀ x ∈ region c, t + q x / flux p x < 0)

/-- A nonzero mass normalizes the actual sum on both arcs, including
when its sign is negative. -/
theorem Admissible.normalize {t : ℝ} (h : Admissible p q t)
    (hq : OnArcs c q) (hz : (∫ z, q z) = 0) :
    ∃ (m : ℝ) (r : Densities c), m ≠ 0 ∧
      ∀ y, flux r y = (q y + t * flux p y) / m := by
  let w := q + t • flux p
  have hw : OnArcs c w := hq.add ((flux_on p).scale t)
  have he : (∫ z, w z) = 0 := by
    change (∫ z, q z + t * flux p z) = 0
    rw [integral_add hq.integrable ((flux_on p).integrable.const_mul t),
      integral_const_mul,hz,flux_integral,mul_zero,add_zero]
  have hm (y : ℝ) (hy : y ∈ region c) : w y = (t + q y / flux p y) * flux p y := by
    change q y + t * flux p y = _
    rw [add_mul,div_mul_cancel₀ _ (flux_ne p hy),add_comm]
  have hi (y : ℝ) (hy : y ∈ Ioo 0 c.L) : flux p y < 0 :=
    by rw [flux_in p hy]; exact neg_neg_of_pos (p.in_pos y hy)
  have ho (y : ℝ) (hy : y ∈ Ioo c.d c.e) : 0 < flux p y :=
    by rw [flux_out p hy]; exact p.out_pos y hy
  rcases h with h|h
  · exact positive_flux (q := w) hw he
      (fun y hy => by rw [hm y (.inl hy)]; exact mul_neg_of_pos_of_neg (h y (.inl hy)) (hi y hy))
      (fun y hy => by rw [hm y (.inr hy)]; exact mul_pos (h y (.inr hy)) (ho y hy))
  · have hw' : OnArcs c (-w) := by simpa using hw.scale (-1)
    obtain ⟨m,r,hn,hr⟩ := positive_flux hw' (by simp only [Pi.neg_apply, integral_neg, he, neg_zero])
      (fun y hy => by
        rw [Pi.neg_apply,hm y (.inl hy)]
        exact neg_neg_of_pos (mul_pos_of_neg_of_neg (h y (.inl hy)) (hi y hy)))
      (fun y hy => by
        rw [Pi.neg_apply,hm y (.inr hy)]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos (h y (.inr hy)) (ho y hy)))
    refine ⟨-m,r,neg_ne_zero.mpr hn,fun y => ?_⟩
    rw [hr,Pi.neg_apply,neg_div,div_neg]
    rfl

theorem normalize_family (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L)) :
    ∃ (m : {t // Admissible p q t} → ℝ) (P : {t // Admissible p q t} → Densities c),
      (∀ t, m t ≠ 0) ∧ (∀ t y, flux (P t) y = (q y + t.val * flux p y) / m t) ∧ RatioFamily P := by
  choose m P h using fun t : {t // Admissible p q t} => t.property.normalize hq hz
  refine ⟨m,P,fun t => (h t).1,fun t => (h t).2,?_⟩
  refine ratio_of_combination (t := Subtype.val) (m := m) p.in_pos hm
    (fun i x hx => ?_) Subtype.val_injective (fun t => (h t).1)
  have he := (h i).2 x
  rw [flux_in _ hx,flux_in _ hx] at he
  have hn : p.u x ≠ 0 := (p.in_pos x hx).ne'
  rw [Pi.div_apply,flux_in p hx,div_neg,add_mul,neg_mul,div_mul_cancel₀ _ hn]
  rw [← neg_neg ((P i).u x),he,← neg_div]
  congr 1
  ring

theorem test_div_iff {m : ℝ} (hm : m ≠ 0) :
    InletTest p (fun y => φ y / m) ↔ InletTest p φ := by
  have he : Overlap p (fun y => φ y / m) ↔ Overlap p φ := by
    simp [Overlap, hm]
  have ho : (∀ y, φ (c.L-y) / m = -(φ y / m)) ↔ ∀ y, φ (c.L-y) = -φ y := by
    simp only [← neg_div, div_left_inj' hm]
  unfold InletTest
  rw [he,ho]

/-- The arclength part of the fixed-combination corollary. The exceptional
set for any one trace has at most one element. Even after allowing the
trace to depend on the parameter, the exceptional set is countable. -/
theorem fixed_combination (hq : OnArcs c q) (hz : (∫ z, q z) = 0)
    (hm : StrictMonoOn (q / flux p) (Ioo 0 c.L) ∨ StrictAntiOn (q / flux p) (Ioo 0 c.L)) :
    ∃ (m : {t // Admissible p q t} → ℝ) (P : {t // Admissible p q t} → Densities c),
      (∀ t, m t ≠ 0) ∧ (∀ t y, flux (P t) y = (q y + t.val * flux p y) / m t) ∧
      (∀ φ, Trace c φ → φ ≠ 0 → {i | ¬ InletTest (P i) (fun y => φ y / m i)}.Subsingleton) ∧
      {i | ∃ φ, Trace c φ ∧ φ ≠ 0 ∧ ¬ InletTest (P i) (fun y => φ y / m i)}.Countable := by
  obtain ⟨m,P,hn,hf,hr⟩ := normalize_family hq hz hm
  refine ⟨m,P,hn,hf,fun φ hφ hne => ?_,?_⟩
  · intro i hi j hj
    exact hr.at_most_one hφ hne (x := i) (y := j) (fun h => hi ((test_div_iff (hn i)).mpr h))
      (fun h => hj ((test_div_iff (hn j)).mpr h))
  · refine hr.countable.mono ?_
    rintro i ⟨φ,hφ,hne,hbad⟩
    exact ⟨φ,hφ,hne,fun h => hbad ((test_div_iff (hn i)).mpr h)⟩

end SingleControl.Inlet
