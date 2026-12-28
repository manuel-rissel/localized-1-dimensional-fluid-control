module

public import Boundary.NeumannCover

/-!
# One logarithmic formula suffices

Fix a half-plane chart with pole off the controlled arc. Assume its
inverse extends in C¹ up to the real line, including at the pole in the
second coordinate neighborhood. We use one formula for the values of the
potential in the open half-plane. Boundary coverage, changes of pole,
the two differentiated formulas, and non-stagnation then follow.

Existence of the chart and the logarithmic representation remain
analytic inputs, as does the existence of the harmonic conjugate pair.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H ψ : Plane → ℝ}

/-- The second parametrization is fixed by the first off the pole.
There is no separate representation formula for it. -/
structure LogChart (c : Chart Ω Γ) (H : Plane → ℝ) where
  F : Plane → Plane
  G : Plane → Plane
  s : ℝ → ℝ
  k : ℝ
  isOpen : IsOpen Ω
  domain : BijOn F upper Ω
  regular : ContDiff ℝ 1 F
  pole : ContDiff ℝ 1 G
  overlap : ∀ z : Plane, 0 ≤ z.2 → z ≠ 0 → G z = F (invertAt k z)
  labels : Continuous s
  increasing : StrictMonoOn s (Icc 1 4)
  gap : k ∈ Ioo (s 2) (s 3)
  wall : ∀ y ∈ gates, F (s y,0) = c.ξ y
  potential : ∃ C : ℝ, ∀ a b : ℝ, 0 < b →
    Real.pi * H (F (a,b)) = C + ∫ y, kernel s a b y

def LogFormula (c : Chart Ω Γ) (H : Plane → ℝ) : Prop := Nonempty (LogChart c H)

namespace LogChart

variable (d : LogChart c H)

theorem main_chart : Representation c H d.F d.s := by
  refine ⟨d.domain,d.regular,d.wall,d.labels.measurable,?_,d.potential⟩
  intro a b hb
  have hc : Continuous (kernel d.s a b) := by
    have hs := d.labels
    have hf := flux_continuous
    unfold kernel
    exact (hf.neg.div_const _).mul (Continuous.log (by fun_prop) (fun y => by positivity))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (1:ℝ)) (b := 4))
  intro y hy
  by_contra h
  exact hy (by simp [kernel,off_gates (fun hg => h (band hg))])

/-- The logarithmic factor arising from the change of pole is harmless
because the pole lies strictly between the two closed gates. -/
theorem gap_integrable :
    Integrable (fun y => (flux y / 2) * Real.log ((d.s y-d.k)^2)) := by
  have h₁ : 0 < (d.s 2-d.k)^2 := sq_pos_of_ne_zero (sub_neg.mpr d.gap.1).ne
  have h₂ : 0 < (d.s 3-d.k)^2 := sq_pos_of_ne_zero (sub_pos.mpr d.gap.2).ne'
  let δ := min ((d.s 2-d.k)^2) ((d.s 3-d.k)^2)
  have hp : 0 < δ := lt_min h₁ h₂
  let g (y : ℝ) := (flux y / 2) * Real.log (max δ ((d.s y-d.k)^2))
  have hc : Continuous g := by
    have hs := d.labels
    exact (flux_continuous.div_const _).mul (Continuous.log (by fun_prop)
      (fun y => (hp.trans_le (le_max_left _ _)).ne'))
  have hsup : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact flux_compact
    intro y hy
    apply subset_closure
    exact fun h => hy (by simp [g,show flux y = 0 from h])
  refine (hc.integrable_of_hasCompactSupport hsup).congr (Eventually.of_forall ?_)
  intro y
  by_cases hy : y ∈ gates
  · have he : δ ≤ (d.s y-d.k)^2 := by
      rcases hy with hy|hy
      · apply (min_le_left _ _).trans
        nlinarith [d.increasing (band (Or.inl hy)) (by norm_num) hy.2,d.gap.1]
      apply (min_le_right _ _).trans
      nlinarith [d.increasing (by norm_num) (band (Or.inr hy)) hy.1,d.gap.2]
    simp [g,max_eq_right he]
  simp [g,off_gates hy]

theorem second_chart : Representation c H d.G (reciprocal d.s d.k) :=
  d.main_chart.invert (order_between d.increasing (Ioo_subset_Icc_self d.gap))
    d.pole d.overlap d.gap_integrable

include d in
theorem wall_label {x : Plane} (hx : x ∈ frontier Ω)
    (hi : x ∉ c.ξ '' Ioo 1 2) (ho : x ∉ c.ξ '' Ioo 3 4) :
    ∃ (F : Plane → Plane) (s : ℝ → ℝ) (a : ℝ),
      Representation c H F s ∧ F (a,0) = x ∧ Ordered s a := by
  have hx' : x ∉ Ω := fun h => hx.2 (by rw [d.isOpen.interior_eq]; exact h)
  rcases wall_covered d.domain d.second_chart.domain d.regular.continuous d.pole.continuous
      d.overlap hx hx' with ⟨a,ha⟩|h
  · by_cases outside : a ≤ d.s 1 ∨ d.s 4 ≤ a
    · obtain ⟨hne,hs⟩ := order_outside d.increasing d.gap outside
      refine ⟨_,_,_,d.second_chart,?_,hs⟩
      have hn := one_div_ne_zero (sub_ne_zero.mpr hne)
      rw [d.overlap _ le_rfl (fun e => hn (congrArg Prod.fst e)),reciprocal_real hne,ha]
    push Not at outside
    refine ⟨_,_,a,d.main_chart,ha,order_between d.increasing ⟨?_,?_⟩⟩
    · by_contra! h
      obtain ⟨y,hy,he⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
        d.labels.continuousOn ⟨outside.1,h⟩
      exact hi ⟨y,hy,(d.wall y (Or.inl hy)).symm.trans (by rw [he,ha])⟩
    by_contra! h
    obtain ⟨y,hy,he⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ) ≤ 4)
      d.labels.continuousOn ⟨h,outside.2⟩
    exact ho ⟨y,hy,(d.wall y (Or.inr hy)).symm.trans (by rw [he,ha])⟩
  exact ⟨_,_,0,d.second_chart,h,reciprocal_order
    (order_between d.increasing (Ioo_subset_Icc_self d.gap))⟩

end LogChart

omit spatialPair in
lemma normalize_order {s : ℝ → ℝ} {k r : ℝ} (ho : Ordered s k) (hr : 0 < r) (m : ℝ) :
    Ordered (fun y => (s y-m)/r) ((k-m)/r) :=
  ⟨fun _ hy => (div_lt_div_iff_of_pos_right hr).mpr (sub_lt_sub_right (ho.1 _ hy) m),
    fun _ hy => (div_lt_div_iff_of_pos_right hr).mpr (sub_lt_sub_right (ho.2 _ hy) m)⟩

/-- From one representation in the open half-plane to both normalized
gradient formulas, including the endpoints of the open gates. -/
theorem LogFormula.formula (h : LogFormula c H) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x) :
    Formula c H := by
  obtain ⟨d⟩ := h
  constructor
  · intro x hx
    obtain ⟨⟨a,b⟩,hb,he⟩ := d.domain.surjOn hx
    change 0 < b at hb
    have r := d.main_chart.normalize hb a
    have ho := normalize_order (order_between d.increasing (Ioo_subset_Icc_self d.gap)) hb a
    refine ⟨_,_,_,⟨r.domain,?_,r.smooth.differentiable (by simp) _,r.wall⟩,ho,
      r.at_i (fun x h => (grad x h).differentiableAt)⟩
    simpa [affine] using he
  intro x hx hi ho
  obtain ⟨F,s,a,r,e,ha⟩ := d.wall_label hx hi ho
  have rn := r.normalize one_pos a
  have he : (F ∘ affine 1 a) (0,0) = x := by simpa [affine] using e
  have hn := normalize_order ha one_pos a
  rw [sub_self,zero_div] at hn
  exact ⟨_,_,⟨rn.domain,he,rn.smooth.differentiable (by simp) _,rn.wall⟩,hn,
    rn.at_zero smooth grad (by rw [he]; exact hx.1) hn⟩

def LogFormula.potentialData (h : LogFormula c H)
    (dom : Domain Ω Γ) (smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (grad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (flux : ∀ y ∈ Ioo (0:ℝ) 5, Transit.dot (c.n y 0,c.n y 1)
      (Extension.field ψ (c.ξ y)) = (c.trace 1 (-(1/4)) y).1)
    (outer : ∀ x ∈ frontier Ω, x ∉ c.ξ '' Ioo 1 4 → ψ x = ψ (c.ξ 1)) :
    PotentialData c :=
  (h.formula smooth grad).potentialData dom smooth grad flux outer

end LocalizedBoundary.HalfPlane
