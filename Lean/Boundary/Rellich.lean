module

public import Boundary.Stream
public import Boundary.Translation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Compactness from control of translations on the plane

A finite set of local averages is sufficient. Cover Ω with balls of
radius r and record the integral over each ball to precision r³.
For the difference u of two functions with the same records, comparison
with any one ball containing x bounds r² |u(x)|² by r⁴ plus the integral
of squared increments over shifts of size at most 2r. Integrate in x
first to use the translation bound. The balls may overlap arbitrarily.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace LocalizedBoundary.Spatial

variable {Ω : Set Plane}

private theorem int_bounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {f : E → ℝ} {S : Set E} (hf : Continuous f) (hb : Bornology.IsBounded S) :
    IntegrableOn f S μ :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem square_area (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = 4 * r^2 := by
  obtain ⟨x,y⟩ := x
  rw [← ball_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_ball hr, Real.volume_real_ball hr]
  ring

/-- Translate the increment integral to a ball centered at the origin. -/
theorem integral_increment (u : Plane → ℝ) (x : Plane) (r : ℝ) :
    (∫ z in ball x r, (u z - u x)^2) = ∫ y in ball (0 : Plane) r, (u (x+y) - u x)^2 := by
  have : (volume : Measure Plane).IsAddLeftInvariant := by
    change Measure.IsAddLeftInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with y
  have iff' : x + y ∈ ball x r ↔ y ∈ ball (0:Plane) r := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hy : y ∈ ball (0:Plane) r
  · rw [indicator_of_mem hy, indicator_of_mem (iff'.mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt iff'.mp hy)]

/-- The choice of a ball near x needs no measurability in x. -/
theorem average_increment_bound {r : ℝ} (hr : 0 < r) {u : Plane → ℝ}
    (hu : Continuous u) {x z : Plane} (hz : x ∈ ball z r)
    (hm : |∫ y in ball z r, u y| ≤ r^3) :
    3 * r^2 * (u x)^2 ≤ r^4 +
      ∫ y in ball (0 : Plane) (2*r), (u (x+y) - u x)^2 := by
  have hsub : ball z r ⊆ ball x (2*r) := by
    intro w hw
    rw [mem_ball, two_mul]
    exact (dist_triangle w z x).trans_lt (add_lt_add hw (mem_ball'.mp hz))
  let f := fun w => (u w - u x)^2
  have hf : Continuous f := (hu.sub continuous_const).pow 2
  have hfi : IntegrableOn f (ball x (2*r)) :=
    int_bounded hf isBounded_ball
  have h₁ : (∫ w in ball z r, f w) ≤ ∫ w in ball x (2*r), f w :=
    setIntegral_mono_set hfi (Eventually.of_forall fun w => sq_nonneg _) (Eventually.of_forall hsub)
  have h₂ : (∫ w in ball z r, (u x)^2 - 2*u x * u w) ≤ ∫ w in ball z r, f w := by
    refine integral_mono (int_bounded (continuous_const.sub (continuous_const.mul hu))
      isBounded_ball) (hfi.mono_set hsub) ?_
    intro w
    dsimp [f]
    nlinarith [sq_nonneg (u w)]
  rw [integral_sub (f := fun _ => (u x)^2) (g := fun w => 2*u x*u w) (int_bounded continuous_const isBounded_ball)
    (int_bounded (continuous_const.mul hu) isBounded_ball),
    integral_const_mul, setIntegral_const, smul_eq_mul, square_area z hr.le] at h₂
  have h₃ : 2*u x * (∫ y in ball z r, u y) ≤ r^2 * (u x)^2 + r^4 := by
    calc
      _ ≤ |2*u x * (∫ y in ball z r, u y)| := le_abs_self _
      _ ≤ 2*|u x| * r^3 := by
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
        have he : |u x| ^ 2 = u x ^ 2 := sq_abs _
        nlinarith only [sq_nonneg (r*|u x|-r^2), congrArg (fun a : ℝ => r^2 * a) he]
  rw [← integral_increment]
  change 3 * r^2 * (u x)^2 ≤ r^4 + ∫ w in ball x (2*r), f w
  linarith only [h₁,h₂,h₃]


/-- A bound for arbitrary translates, with the integral restricted to Ω. -/
theorem restricted_translation (ho : IsOpen Ω)
    {q : Plane → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q)
    (hs : tsupport q ⊆ Ω) (hg : ‖gradTest Ω q h k‖ ≤ 1) (y : Plane) :
    (∫ x in Ω, (q (x+y)-q x)^2) ≤ 4 * ‖y‖^2 := by
  have hk : HasCompactSupport (fun x => (q (x+y) - q x)^2) :=
    ((k.comp_homeomorph (Homeomorph.addRight y)).sub k).comp_left
      (g := fun v : ℝ => v^2) (by norm_num)
  have hc : Continuous (fun x => (q (x+y) - q x)^2) :=
    ((h.continuous.comp (continuous_id.add continuous_const)).sub h.continuous).pow 2
  refine (setIntegral_le_integral (hc.integrable_of_hasCompactSupport hk)
    (Eventually.of_forall (fun x => sq_nonneg _))).trans ?_
  simpa only [sub_neg_eq_add,norm_neg] using translation_sq ho q h k hs hg (-y)

private theorem difference_translation (hb : Bornology.IsBounded Ω) {u v : Plane → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (tu : ∀ y : Plane, (∫ x in Ω, (u (x+y)-u x)^2) ≤ 4 * ‖y‖^2)
    (tv : ∀ y : Plane, (∫ x in Ω, (v (x+y)-v x)^2) ≤ 4 * ‖y‖^2) (y : Plane) :
    (∫ x in Ω, ((u-v) (x+y)-(u-v) x)^2) ≤ 16 * ‖y‖^2 := by
  have hi (q : Plane → ℝ) (hq : Continuous q) :
      IntegrableOn (fun x => (q (x+y)-q x)^2) Ω :=
    int_bounded (((hq.comp (continuous_id.add continuous_const)).sub hq).pow 2) hb
  have h : (∫ x in Ω, ((u-v) (x+y)-(u-v) x)^2) ≤
      ∫ x in Ω, 2 * (u (x+y)-u x)^2 + 2 * (v (x+y)-v x)^2 := by
    refine integral_mono (hi _ (hu.sub hv)) (((hi u hu).const_mul 2).add
      ((hi v hv).const_mul 2)) ?_
    intro x
    simp only [Pi.sub_apply]
    nlinarith only [sq_nonneg (u (x+y)-u x + (v (x+y)-v x))]
  rw [integral_add ((hi u hu).const_mul 2) ((hi v hv).const_mul 2),
    integral_const_mul, integral_const_mul] at h
  linarith only [h, tu y, tv y]

/-- Integrating the local comparison before estimating the increments
avoids the need to bound the multiplicity of the finite cover. -/
theorem local_averages_estimate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {r : ℝ} (hr : 0 < r) {u : Plane → ℝ} (hu : Continuous u)
    (ht : ∀ y : Plane, (∫ x in Ω, (u (x+y)-u x)^2) ≤ 16 * ‖y‖^2)
    (hf : ∀ x ∈ Ω, ∃ z : Plane, x ∈ ball z r ∧ |∫ y in ball z r, u y| ≤ r^3) :
    (∫ x in Ω, (u x)^2) ≤ (volume.real Ω + 1024) * r^2 := by
  let A := ball (0:Plane) (2*r)
  let f := fun x y : Plane => (u (x+y)-u x)^2
  have hc : Continuous (Function.uncurry f) :=
    ((hu.comp (continuous_fst.add continuous_snd)).sub (hu.comp continuous_fst)).pow 2
  have hi : Integrable (Function.uncurry f) ((volume.restrict Ω).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]
    exact int_bounded hc (hb.prod isBounded_ball)
  have hleft : (∫ x in Ω, 3 * r^2 * (u x)^2) ≤
      ∫ x in Ω, r^4 + ∫ y in A, f x y := by
    refine integral_mono_ae (int_bounded (continuous_const.mul (hu.pow 2)) hb)
      ((int_bounded continuous_const hb).add hi.integral_prod_left) ?_
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    obtain ⟨z,hz,hm⟩ := hf x hx
    exact average_increment_bound hr hu hz hm
  have hright : (∫ y in A, ∫ x in Ω, f x y) ≤ ∫ _y in A, 64 * r^2 := by
    refine integral_mono_ae hi.integral_prod_right (int_bounded continuous_const isBounded_ball) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet A from measurableSet_ball)]
      with y hy
    have hyn : ‖y‖ < 2*r := by simpa only [A,mem_ball,dist_zero_right] using hy
    exact (ht y).trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg y) hyn.le 2])
  have hconst : IntegrableOn (fun _ : Plane => r^4) Ω := int_bounded continuous_const hb
  rw [integral_const_mul, integral_add (g := fun x => ∫ y in A, f x y) hconst hi.integral_prod_left,
    setIntegral_const, smul_eq_mul, integral_integral_swap hi] at hleft
  rw [setIntegral_const, smul_eq_mul, show volume.real A = 4 * (2*r)^2 from
    square_area 0 (by positivity)] at hright
  have hpos := measureReal_nonneg (μ := (volume : Measure Plane)) (s := Ω)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * r^2)
  nlinarith only [hleft, hright, mul_nonneg hpos (show 0 ≤ r^4 by positivity),
    show 0 ≤ r^4 by positivity]


/-- A large spatial translation separates the support from its translate. -/
theorem disjoint_shift (hb : Bornology.IsBounded Ω) :
    ∃ y : Plane, ∀ x ∈ Ω, x+y ∉ Ω := by
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  obtain ⟨y, hy⟩ := exists_norm_eq Plane (show 0 ≤ 2 * |r| by positivity)
  refine ⟨y, ?_⟩
  intro x hx hxy
  have h : ‖x+y‖ + ‖x‖ < r+r := by
    simpa only [mem_ball,dist_zero_right] using
      add_lt_add (Metric.mem_ball.mp (hr hxy)) (Metric.mem_ball.mp (hr hx))
  have hx' := norm_sub_le (x+y) x
  rw [add_sub_cancel_left,hy] at hx'
  linarith [le_abs_self r]

/-- A uniform bound on the local integrals used to encode the tests. -/
theorem local_integrals_bounded (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ M : ℝ, ∀ (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q),
      tsupport q ⊆ Ω → ‖gradTest Ω q h k‖ ≤ 1 →
      ∀ (z : Plane) (r : ℝ), |∫ x in ball z r, q x| ≤ M := by
  obtain ⟨y, hy⟩ := disjoint_shift hb
  refine ⟨volume.real Ω + 4 * ‖y‖^2, ?_⟩
  intro q h k hs hg z r
  have hoff (x : Plane) (hx : x ∉ Ω) : q x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx'))
  have h₂ : (∫ x in Ω, (q x)^2) ≤ 4 * ‖y‖^2 := by
    refine le_trans (le_of_eq ?_) (restricted_translation ho h k hs hg y)
    exact setIntegral_congr_fun ho.measurableSet (fun x hx => by
      simp only [hoff (x+y) (hy x hx), zero_sub, neg_sq])
  have hi : Integrable (fun x => ‖q x‖) :=
    (h.continuous.integrable_of_hasCompactSupport k).norm
  have hi₁ : IntegrableOn (fun _ : Plane => (1:ℝ)) Ω := int_bounded continuous_const hb
  have hi₂ : IntegrableOn (fun x => (q x)^2) Ω := int_bounded (h.continuous.pow 2) hb
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm q).trans ((setIntegral_le_integral hi
    (Eventually.of_forall fun x => norm_nonneg _)).trans ?_)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ω) (f := fun x => ‖q x‖) (fun x hx => by simp [hoff x hx])]
  have hup : (∫ x in Ω, ‖q x‖) ≤ ∫ x in Ω, 1 + (q x)^2 := by
    refine integral_mono hi.integrableOn (hi₁.add hi₂) ?_
    intro x
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (q x + 1),sq_nonneg (q x - 1)]
  rw [integral_add hi₁ hi₂, setIntegral_const,smul_eq_mul,mul_one] at hup
  exact hup.trans (add_le_add le_rfl h₂)

theorem scalar_sq_integral {q : Plane → ℝ} {u : Scalar Ω}
    (he : q =ᵐ[volume.restrict Ω] ⇑u) :
    ‖u‖^2 = ∫ x in Ω, (q x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,Real.inner_apply,pow_two]

/-- Approximation in the graph of the first derivatives is not needed to
construct a finite net in L². A finite collection of local integrals
distinguishes the tests to any prescribed accuracy. -/
theorem compact_tests (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    TotallyBounded {u : Scalar Ω | ∃ (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
      (k : HasCompactSupport q), tsupport q ⊆ Ω ∧ q =ᵐ[volume.restrict Ω] ⇑u ∧
      ‖gradTest Ω q h k‖ ≤ 1} := by
  classical
  let A := {u : Scalar Ω | ∃ (q : Plane → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) q)
      (k : HasCompactSupport q), tsupport q ⊆ Ω ∧ q =ᵐ[volume.restrict Ω] ⇑u ∧
      ‖gradTest Ω q h k‖ ≤ 1}
  choose q h k hq using fun u : A => u.property
  obtain ⟨M, hM⟩ := local_integrals_bounded ho hb
  refine Metric.totallyBounded_of_finite_discretization ?_
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => (volume.real Ω + 1024) * r^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => (volume.real Ω + 1024) * r^2) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (hlim.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  obtain ⟨Z, hz, cover⟩ := Metric.totallyBounded_iff.mp
    (hb.isCompact_closure.totallyBounded) r hr
  obtain ⟨T, ht, cover'⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := -M) (b := M)).totallyBounded (r^3/2) (by positivity)
  obtain ⟨_⟩ := hz.nonempty_fintype
  obtain ⟨_⟩ := ht.nonempty_fintype
  let m := fun (u : A) (z : Z) => ∫ x in ball (z : Plane) r, q u x
  have code (u : A) (z : Z) : ∃ t : T, dist (m u z) (t:ℝ) < r^3/2 := by
    have hh := hM _ (h u) (k u) (hq u).1 (hq u).2.2 z r
    obtain ⟨t,ht',hm⟩ := Set.mem_iUnion₂.mp (cover' (abs_le.mp hh))
    exact ⟨⟨t,ht'⟩, hm⟩
  choose F hF using code
  refine ⟨Z → T, inferInstance, F, ?_⟩
  intro u v huv
  have near : ∀ x ∈ Ω, ∃ z : Plane, x ∈ ball z r ∧ |∫ y in ball z r, (q u-q v) y| ≤ r^3 := by
    intro x hx
    obtain ⟨z,hz',hx'⟩ := Set.mem_iUnion₂.mp (cover (subset_closure hx))
    refine ⟨z,hx',?_⟩
    have hu := hF u ⟨z,hz'⟩
    rw [huv] at hu
    have hdist := (dist_triangle_right _ _ _).trans_lt
      (add_lt_add hu (hF v ⟨z,hz'⟩))
    rw [Real.dist_eq,add_halves] at hdist
    simp only [Pi.sub_apply]
    rw [integral_sub (int_bounded (h u).continuous isBounded_ball)
      (int_bounded (h v).continuous isBounded_ball)]
    exact hdist.le
  have trans (p : A) := restricted_translation ho (h p) (k p) (hq p).1 (hq p).2.2
  have hd := local_averages_estimate ho hb hr ((h u).continuous.sub (h v).continuous)
    (difference_translation hb (h u).continuous (h v).continuous (trans u) (trans v)) near
  have hu : q u - q v =ᵐ[volume.restrict Ω] ⇑(u.val - v.val) :=
    ((hq u).2.1.sub (hq v).2.1).trans (Lp.coeFn_sub _ _).symm
  rw [← scalar_sq_integral hu] at hd
  rw [dist_eq_norm]
  exact lt_of_not_ge fun hge => (hd.trans_lt he).not_ge (pow_le_pow_left₀ hε.le hge 2)

end LocalizedBoundary.Spatial
