module

public import Boundary.Averaging
public import Boundary.Primitive
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The retained part of the inlet pulse

The area element in inlet coordinates carries one factor of the step size.
The incorrect survival decisions are confined to an interval of length
at most twice the normalized depth error. This gives a second factor of
the step size, also obtained when freezing the transported test at entry.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary

open Filter Set MeasureTheory

/-- The signed depth has error at most B times the inlet speed times d².
Only points with a nonzero frozen integrand need this expansion. -/
structure RetainedSlice (d B L M r : ℝ) (keep : Set ℝ) (U V : ℝ → ℝ) : Prop where
  measurable : MeasurableSet keep
  entry : keep ⊆ Ioc (0:ℝ) (5/4)
  frozen : Integrable U
  moved : Integrable V
  bounded : ∀ x, |U x| ≤ M
  change : ∀ x ∈ keep, |V x - U x| ≤ L * d
  depth : ∀ x ∈ Ioc (0:ℝ) (5/4), U x ≠ 0 → ∃ (f D : ℝ), 0 < f ∧
    |D - d*f*(r-x)| ≤ B*f*d^2 ∧ (x ∈ keep ↔ 0 < D)

variable {d C B L M r : ℝ} {keep : Set ℝ} {U V : ℝ → ℝ}

/-- Outside the thin band, entry contributes exactly when the affine
depth is positive, provided its frozen contribution can be nonzero. -/
theorem RetainedSlice.outside (h : RetainedSlice d B L M r keep U V)
    (hd : 0 < d) (hB : 0 ≤ B) (hr : r ∈ Icc 0 (5/4)) {x : ℝ}
    (hx : x ∉ Icc (r-B*d) (r+B*d)) :
    keep.indicator U x = (Ioc 0 r).indicator U x := by
  by_cases hu : U x = 0
  · simp [Set.indicator, hu]
  by_cases he : x ∈ Ioc (0:ℝ) (5/4)
  · obtain ⟨f, D, hf, herr, hk⟩ := h.depth x he hu
    have hdf := mul_pos hd hf
    rcases lt_or_ge x (r-B*d) with hl|hl
    · have hpos : 0 < D := by
        linarith [mul_pos hdf (sub_pos.mpr hl), (abs_le.mp herr).1]
      have hxr : x ≤ r := by linarith [mul_nonneg hB hd.le]
      rw [indicator_of_mem (hk.mpr hpos), indicator_of_mem (show x ∈ Ioc 0 r from ⟨he.1,hxr⟩)]
    · have hu' : r+B*d < x := lt_of_not_ge fun ha => hx ⟨hl,ha⟩
      have hneg : ¬ 0 < D := by
        linarith [mul_pos hdf (sub_pos.mpr hu'), (abs_le.mp herr).2]
      have hxr : x ∉ Ioc 0 r := fun hx' => by linarith [hx'.2]
      rw [indicator_of_notMem (mt hk.mp hneg), indicator_of_notMem hxr]
  · have hxr : x ∉ Ioc 0 r := fun hx' => he ⟨hx'.1,hx'.2.trans hr.2⟩
    rw [indicator_of_notMem (mt (fun hxk => h.entry hxk) he), indicator_of_notMem hxr]

/-- The error of the survival cutoff is bounded by the length of
the uncertainty interval times the supremum of the frozen density. -/
theorem RetainedSlice.band (h : RetainedSlice d B L M r keep U V)
    (hd : 0 < d) (hB : 0 ≤ B) (hr : r ∈ Icc 0 (5/4)) :
    |(∫ x in keep, U x) - ∫ x in (0:ℝ)..r, U x| ≤ 2*M*B*d := by
  let J := Icc (r-B*d) (r+B*d)
  let D := fun x => keep.indicator U x - (Ioc 0 r).indicator U x
  have hzero (x : ℝ) (hx : x ∉ J) : D x = 0 := sub_eq_zero.mpr (h.outside hd hB hr hx)
  have hbound (x : ℝ) (_hx : x ∈ J) : ‖D x‖ ≤ M := by
    have hM := (abs_nonneg _).trans (h.bounded x)
    rw [Real.norm_eq_abs]
    by_cases hk : x ∈ keep <;> by_cases hi : x ∈ Ioc 0 r <;>
      simp only [D, Set.indicator, hk, hi, ite_true, ite_false] <;> simp [h.bounded x,hM]
  rw [intervalIntegral.integral_of_le hr.1, ← integral_indicator h.measurable,
    ← integral_indicator measurableSet_Ioc,
    ← integral_sub (h.frozen.indicator h.measurable) (h.frozen.indicator measurableSet_Ioc),
    ← Real.norm_eq_abs]
  change ‖∫ x, D x‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hbound).trans_eq ?_
  have hBD := mul_nonneg hB hd.le
  rw [Real.volume_real_Icc_of_le (by linarith : r-B*d ≤ r+B*d)]
  ring

/-- The movement of the test and the uncertain survival band together
give a first-order error before scaling by the incoming area. -/
theorem RetainedSlice.error (h : RetainedSlice d B L M r keep U V)
    (hd : 0 < d) (hB : 0 ≤ B) (hL : 0 ≤ L) (hr : r ∈ Icc 0 (5/4)) :
    |(∫ x in keep, V x) - ∫ x in (0:ℝ)..r, U x| ≤ (5/4*L + 2*M*B)*d := by
  have hsize : volume.real keep ≤ 5/4 := by
    refine (measureReal_mono h.entry measure_Ioc_lt_top.ne).trans_eq ?_
    rw [Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 5/4), sub_zero]
  have hmove : |(∫ x in keep, V x) - ∫ x in keep, U x| ≤ L*d*(5/4) := by
    rw [← integral_sub h.moved.integrableOn h.frozen.integrableOn, ← Real.norm_eq_abs]
    have hfin : volume keep < ⊤ := (measure_mono h.entry).trans_lt measure_Ioc_lt_top
    exact (norm_setIntegral_le_of_norm_le_const (C := L*d) hfin (fun x hx => by
      rw [Real.norm_eq_abs]; exact h.change x hx)).trans
        (mul_le_mul_of_nonneg_left hsize (mul_nonneg hL hd.le))
  exact (abs_sub_le _ (∫ x in keep, U x) _).trans
    ((add_le_add hmove (h.band hd hB hr)).trans_eq (by ring))


/-- For one cycle, the pairing increment is the old-particle contribution
plus the integral over the retained entrants. In the coordinate y = λ,
the constant arclength Jacobian is absorbed into U and V. -/
def CellEstimate (d C B L M inc g : ℝ) : Prop :=
  0 ≤ B ∧ 0 ≤ L ∧
    ∃ cut : ℝ → ℝ, (∀ y ∈ Ioc (1:ℝ) 2, cut y ∈ Icc 0 (5/4)) ∧
    ∃ (keep : ℝ → Set ℝ) (U V : ℝ → ℝ → ℝ),
    (∀ y ∈ Ioc (1:ℝ) 2, RetainedSlice d B L M (cut y) (keep y) (U y) (V y)) ∧
    IntervalIntegrable (fun y => ∫ x in keep y, V y x) volume (1:ℝ) 2 ∧
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..cut y, U y x) volume (1:ℝ) 2 ∧
    |inc - d * ∫ y in (1:ℝ)..2, ∫ x in keep y, V y x| ≤ C*d^2 ∧
    (∫ y in (1:ℝ)..2, ∫ x in (0:ℝ)..cut y, U y x) = g

/-- The two first-order errors for new entrants acquire a factor d from
the entering flux. The old particles already have a second-order error. -/
theorem CellEstimate.error {inc g : ℝ} (h : CellEstimate d C B L M inc g) (hd : 0 < d) :
    |inc - d*g| ≤ (C + (5/4*L + 2*M*B))*d^2 := by
  obtain ⟨hB,hL,cut,cut_mem,K,U,V,slice,hv,hu,hinc,hg⟩ := h
  let F := fun y => ∫ x in K y, V y x
  let G := fun y => ∫ x in (0:ℝ)..cut y, U y x
  have hp : |(∫ y in (1:ℝ)..2, F y) - g| ≤ (5/4*L + 2*M*B)*d := by
    rw [← hg]
    change |(∫ y in (1:ℝ)..2, F y) - ∫ y in (1:ℝ)..2, G y| ≤ _
    rw [← intervalIntegral.integral_sub hv hu, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (5/4*L + 2*M*B)*d) ?_).trans_eq (by norm_num)
    intro y hy
    rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hy
    have hr : cut y ∈ Icc 0 (5/4) := by
      exact cut_mem y hy
    rw [Real.norm_eq_abs]
    exact (slice y hy).error hd hB hL hr
  have hscaled : |d*(∫ y in (1:ℝ)..2, F y) - d*g| ≤ d*((5/4*L + 2*M*B)*d) := by
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hp hd.le
  exact (abs_sub_le _ (d*(∫ y in (1:ℝ)..2, F y)) _).trans
    ((add_le_add hinc hscaled).trans_eq (by ring))

/-- Inserting the cell estimate into the quadrature argument. -/
theorem PairingData.of_cells {S : ℝ} (hS : 0 < S) {X : ℕ → ℝ} {T : ℝ}
    (A : ℕ → ℕ → ℝ) (g : ℝ → ℝ) {C B L M H : ℝ} (hg : Continuous g)
    (hLip : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ H * |x-y|)
    (h0 : ∀ᶠ n in atTop, A n 0 = 0) (hend : ∀ᶠ n in atTop, A n n = X n)
    (hT : (∫ t in (0:ℝ)..S, g t) = T)
    (hc : ∀ᶠ n : ℕ in atTop, ∀ j < n,
      CellEstimate (S/n) C B L M (A n (j+1) - A n j) (g (j*(S/n)))) :
    PairingData S X T := by
  refine ⟨A,g,C+(5/4*L + 2*M*B),H,hg,hLip,h0,hend,hT,?_⟩
  filter_upwards [eventually_gt_atTop 0, hc] with n hn hs
  intro j hj
  exact (hs j hj).error (div_pos hS (by exact_mod_cast hn))

/-- Pairing identities for one transported test, with the signed depth
estimate, the movement bound and the old-particle error given separately. -/
def CellPairingData (S : ℝ) (X : ℕ → ℝ) (T : ℝ) : Prop :=
  ∃ (A : ℕ → ℕ → ℝ) (g : ℝ → ℝ) (C B L M H : ℝ), Continuous g ∧
    (∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S, |g x - g y| ≤ H * |x-y|) ∧
    (∀ᶠ n in atTop, A n 0 = 0) ∧
    (∀ᶠ n in atTop, A n n = X n) ∧
    (∫ t in (0:ℝ)..S, g t) = T ∧
    (∀ᶠ n : ℕ in atTop, ∀ j < n,
      CellEstimate (S/n) C B L M (A n (j+1) - A n j) (g (j*(S/n))))

theorem CellPairingData.toPairingData {S : ℝ} {X : ℕ → ℝ} {T : ℝ}
    (h : CellPairingData S X T) (hS : 0 < S) : PairingData S X T := by
  obtain ⟨A,g,C,B,L,M,H,hg,hLip,h0,hend,hT,hc⟩ := h
  exact PairingData.of_cells hS A g hg hLip h0 hend hT hc

/-- Old particles carry the initial scalar w. The test increment δ is
zero for lost particles, and bounded by the Taylor remainder for the rest. -/
theorem old_particle_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w δ : α → ℝ} {N E : ℝ} (hw : Integrable w μ) (hN : (∫ z, |w z| ∂μ) ≤ N)
    (hE : 0 ≤ E) (hδ : ∀ᵐ z ∂μ, |δ z| ≤ E*d^2) :
    |∫ z, w z * δ z ∂μ| ≤ N*E*d^2 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.abs.mul_const (E*d^2)) ?_).trans ?_
  · filter_upwards [hδ] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · rw [integral_mul_const, mul_assoc N]
    exact mul_le_mul_of_nonneg_right hN (mul_nonneg hE (sq_nonneg _))

/-- The frozen inlet component at time s. The weight p includes the
arclength Jacobian from the affine change to λ. -/
def frozenPulse (f : ℝ → ℝ) (b : ℝ × ℝ → ℝ) (p : ℝ → ℝ) (s y x : ℝ) : ℝ :=
  p y * (f y ^ 2 * pulseSignal f b (s,x))

/-- For the specific signal produced by inverting the inlet operator, the
cutoff integral over all labels is the desired steady flux pairing. -/
theorem frozenPulse_integral {S : ℝ} {f : ℝ → ℝ} {b : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ y ∈ Ioo (1:ℝ) 2, 0 < f y)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : tsupport b ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (p : ℝ → ℝ) (s : ℝ) :
    (∫ y in (1:ℝ)..2, ∫ x in (0:ℝ)..inletThreshold y, frozenPulse f b p s y x) =
      ∫ y in (1:ℝ)..2, p y * (inletThreshold y * f y * b (s,y)) := by
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only [frozenPulse]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    pulseSignal_integral hf hp hb hs s hy]

/-- Build the cell estimate directly from the particle decomposition,
the pointwise Taylor bound, and the estimates in entry coordinates. -/
theorem CellEstimate.of_pulse {S s inc : ℝ} {f : ℝ → ℝ} {b : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hp : ∀ y ∈ Ioo (1:ℝ) 2, 0 < f y)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hs : tsupport b ⊆ Ioo 0 S ×ˢ Ioo 1 2)
    (p : ℝ → ℝ) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w δ : α → ℝ} {N E : ℝ} (hw : Integrable w μ) (hN : (∫ z, |w z| ∂μ) ≤ N)
    (hE : 0 ≤ E) (hδ : ∀ᵐ z ∂μ, |δ z| ≤ E*d^2)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (K : ℝ → Set ℝ) (v : ℝ → ℝ → ℝ)
    (hr : ∀ y ∈ Ioc (1:ℝ) 2, RetainedSlice d B L M (inletThreshold y)
      (K y) (frozenPulse f b p s y) (v y))
    (hv : IntervalIntegrable (fun y => ∫ x in K y, v y x) volume (1:ℝ) 2)
    (hu : IntervalIntegrable
      (fun y => ∫ x in (0:ℝ)..inletThreshold y, frozenPulse f b p s y x) volume (1:ℝ) 2)
    (hinc : inc = (∫ z, w z * δ z ∂μ) + d * ∫ y in (1:ℝ)..2, ∫ x in K y, v y x) :
    CellEstimate d (N*E) B L M inc
      (∫ y in (1:ℝ)..2, p y * (inletThreshold y * f y * b (s,y))) := by
  refine ⟨hB,hL,inletThreshold,?_,K, frozenPulse f b p s,v,hr,hv,hu,?_, frozenPulse_integral hf hp hb hs p s⟩
  · intro y hy
    unfold inletThreshold
    constructor <;> linarith [hy.1,hy.2]
  rw [hinc, add_sub_cancel_right]
  exact old_particle_error hw hN hE hδ


/-- Follow one autonomous pulse for displacement m. The observable u
is the signed depth, or the transported test with time held fixed.
Its directional derivative differs from the entry value c by at most E d. -/
def FrozenLeg (d E m c u v : ℝ) : Prop :=
  ∃ q q' : ℝ → ℝ, q 0 = u ∧ q m = v ∧ ContinuousOn q (Icc 0 m) ∧
    (∀ t ∈ Ioo 0 m, HasDerivAt q (q' t) t) ∧ (∀ t ∈ Ioo 0 m, |q' t - c| ≤ E*d)

theorem FrozenLeg.error {E m c u v : ℝ} (h : FrozenLeg d E m c u v) (hm : 0 ≤ m) :
    |v-u-c*m| ≤ E*d*m := by
  obtain ⟨q,q',hu,hv,hq,hd,hb⟩ := h
  rcases hm.eq_or_lt with he|hp
  · rw [← hv, ← hu, ← he]
    simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope q q' hp hq hd
  rw [sub_zero,hv,hu,eq_div_iff hp.ne'] at he
  rw [← he, ← sub_mul, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (hb t ht) hp.le

/-- The first displacement remaining after entry at x is d(5/4-x).
Reversal and outflow have displacements d/4 with opposite signs. -/
def ThreeLegs (d E x X Y u v : ℝ) : Prop :=
  ∃ a b, FrozenLeg d E (d*(5/4-x)) X u a ∧ FrozenLeg d E (d/4) (-Y) a b ∧
    FrozenLeg d E (d/4) (-X) b v

theorem ThreeLegs.error {E x X Y u v : ℝ} (h : ThreeLegs d E x X Y u v)
    (hd : 0 < d) (hE : 0 ≤ E) (hx : x ∈ Icc (0:ℝ) (5/4)) :
    |v-u-d*(X*(1-x)-Y/4)| ≤ 7/4*E*d^2 := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  have h₁' := abs_le.mp (h₁.error (mul_nonneg hd.le (sub_nonneg.mpr hx.2)))
  have h₂' := abs_le.mp (h₂.error (by positivity))
  have h₃' := abs_le.mp (h₃.error (by positivity))
  have hx' := mul_nonneg (mul_nonneg hE (sq_nonneg d)) hx.1
  exact abs_le.mpr ⟨by linarith [h₁'.1,h₂'.1,h₃'.1], by linarith [h₁'.2,h₂'.2,h₃'.2]⟩

/-- Depth expansion in the rescaled label y. On compact portions of
the inlet the constant E can be measured in units of f, since f is
bounded below there. -/
theorem ThreeLegs.depth {E f x y D : ℝ} (h : ThreeLegs d (E*f) x f (y*f) 0 D)
    (hd : 0 < d) (hE : 0 ≤ E) (hf : 0 < f) (hx : x ∈ Ioc (0:ℝ) (5/4)) :
    |D-d*f*(inletThreshold y-x)| ≤ 7/4*E*f*d^2 := by
  have he := h.error hd (mul_nonneg hE hf.le) ⟨hx.1.le,hx.2⟩
  unfold inletThreshold
  convert he using 1
  · congr 1
    ring
  · ring

/-- For a particle present at the beginning of the whole cycle, X and
Y are the directional derivatives of p there. After the spatial motion,
move time by d. The backward equation cancels all first-order terms. -/
theorem ThreeLegs.test_error {E X Y T u v w : ℝ} (h : ThreeLegs d E 0 X Y u v)
    (ht : FrozenLeg d E d T v w) (hp : T + (X - Y/4) = 0) (hd : 0 < d) (hE : 0 ≤ E) :
    |w-u| ≤ 11/4*E*d^2 := by
  have hspace := abs_le.mp (h.error hd hE ⟨le_rfl, by norm_num⟩)
  have htime := abs_le.mp (ht.error hd.le)
  have hcancel := congrArg (fun z => d*z) hp
  exact abs_le.mpr ⟨by linarith [hspace.1,htime.1], by linarith [hspace.2,htime.2]⟩

section Curves

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} {P : W → ℝ} {Z : W → W} {z : W} {m A c : ℝ}

/-- A single characteristic followed in displacement time. The velocity
and the variation of the directional derivative are controlled on the arc.
For depth the constant c is the entry normal speed, with its sign. -/
structure ObservedLeg (P : W → ℝ) (γ : ℝ → W) (Z : W → W) (z : W)
    (m A L c : ℝ) : Prop where
  flow : ∀ t ∈ Icc 0 m, HasDerivAt γ (Z (γ t)) t
  speed : ∀ t ∈ Icc 0 m, ‖Z (γ t)‖ ≤ A
  smooth : ∀ t ∈ Icc 0 m, DifferentiableAt ℝ P (γ t)
  variation : ∀ t ∈ Icc 0 m, |fderiv ℝ P (γ t) (Z (γ t)) - c| ≤ L * ‖γ t - z‖

theorem ObservedLeg.travel (h : ObservedLeg P γ Z z m A L c) {s : ℝ}
    (hstart : ‖γ 0 - z‖ ≤ A * s) (t : ℝ) (ht : t ∈ Icc 0 m) :
    ‖γ t-z‖ ≤ A*(s+t) := by
  have hmove := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun a ha => (h.flow a ha).hasDerivWithinAt)
    (fun a ha => h.speed a (Ico_subset_Icc_self ha)) t ht
  rw [sub_zero] at hmove
  exact (norm_sub_le_norm_sub_add_norm_sub (γ t) (γ 0) z).trans
    ((add_le_add hmove hstart).trans_eq (by ring))

theorem ObservedLeg.freeze (h : ObservedLeg P γ Z z m A L c) {s : ℝ}
    (hstart : ‖γ 0 - z‖ ≤ A * s) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hdisp : s+m ≤ 7/4*d) :
    FrozenLeg d (L*(7/4*A)) m c (P (γ 0)) (P (γ m)) := by
  have hder (t : ℝ) (ht : t ∈ Icc 0 m) :
      HasDerivAt (P ∘ γ) (fderiv ℝ P (γ t) (Z (γ t))) t :=
    (h.smooth t ht).hasFDerivAt.comp_hasDerivAt t (h.flow t ht)
  refine ⟨P ∘ γ, fun t => fderiv ℝ P (γ t) (Z (γ t)),rfl,rfl,
    fun t ht => (hder t ht).continuousAt.continuousWithinAt,
    fun t ht => hder t (Ioo_subset_Icc_self ht), ?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  refine (h.variation t ht').trans ?_
  rw [mul_assoc L]
  refine mul_le_mul_of_nonneg_left ((h.travel hstart t ht').trans ?_) hL
  exact (mul_le_mul_of_nonneg_left (by linarith [ht.2] : s+t ≤ 7/4*d) hA).trans_eq (by ring)

/-- The three autonomous arcs have total displacement at most 7d/4.
Thus one common bound applies to all three directional derivatives. -/
theorem ThreeLegs.of_curves {γ₁ γ₂ γ₃ : ℝ → W} {X Y : W → W} {cX cY x : ℝ}
    (h₁ : ObservedLeg P γ₁ X z (d*(5/4-x)) A L cX)
    (h₂ : ObservedLeg P γ₂ (-Y) z (d/4) A L (-cY))
    (h₃ : ObservedLeg P γ₃ (-X) z (d/4) A L (-cX))
    (hz : γ₁ 0 = z) (ha : γ₂ 0 = γ₁ (d*(5/4-x))) (hb : γ₃ 0 = γ₂ (d/4))
    (hd : 0 < d) (hA : 0 ≤ A) (hL : 0 ≤ L) (hx : x ∈ Icc (0:ℝ) (5/4)) :
    ThreeLegs d (L*(7/4*A)) x cX cY (P z) (P (γ₃ (d/4))) := by
  have h0 : ‖γ₁ 0-z‖ ≤ A*0 := by simp [hz]
  have hm := mul_nonneg hd.le (sub_nonneg.mpr hx.2)
  have h1 : ‖γ₂ 0-z‖ ≤ A*(0+d*(5/4-x)) := by
    rw [ha]
    exact h₁.travel h0 _ ⟨hm,le_rfl⟩
  have h2 : ‖γ₃ 0-z‖ ≤ A*(0+d*(5/4-x)+d/4) := by
    rw [hb]
    exact h₂.travel h1 _ ⟨by positivity,le_rfl⟩
  have hdx := mul_nonneg hd.le hx.1
  refine ⟨P (γ₁ (d*(5/4-x))),P (γ₂ (d/4)),?_,?_,?_⟩
  · simpa only [hz] using h₁.freeze h0 hA hL (by linarith)
  · simpa only [ha] using h₂.freeze h1 hA hL (by linarith)
  · simpa only [hb] using h₃.freeze h2 hA hL (by linarith)

end Curves


section Survival

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {γ : ℝ → W} {P : W → ℝ} {Z : W → W} {z : W} {m A c : ℝ}

/-- An inward (respectively outward) component bounded away from zero
at the inlet stays inward (respectively outward) during a short leg. -/
theorem ObservedLeg.trend (h : ObservedLeg P γ Z z m A L c) {s : ℝ}
    (hstart : ‖γ 0 - z‖ ≤ A * s) (hA : 0 ≤ A) (hL : 0 ≤ L) (hdisp : s+m ≤ 7/4*d) :
    (L*(7/4*A)*d < c → StrictMonoOn (P ∘ γ) (Icc 0 m)) ∧
    (c < -(L*(7/4*A)*d) → StrictAntiOn (P ∘ γ) (Icc 0 m)) := by
  have hder (t : ℝ) (ht : t ∈ Icc 0 m) :
      HasDerivAt (P ∘ γ) (fderiv ℝ P (γ t) (Z (γ t))) t :=
    (h.smooth t ht).hasFDerivAt.comp_hasDerivAt t (h.flow t ht)
  have hcont : ContinuousOn (P ∘ γ) (Icc 0 m) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ interior (Icc 0 m)) :
      |deriv (P ∘ γ) t - c| ≤ L*(7/4*A)*d := by
    have ht' := interior_subset ht
    rw [(hder t ht').deriv, mul_assoc L]
    refine (h.variation t ht').trans (mul_le_mul_of_nonneg_left
      ((h.travel hstart t ht').trans ?_) hL)
    exact (mul_le_mul_of_nonneg_left (by linarith [ht'.2] : s+t ≤ 7/4*d) hA).trans_eq (by ring)
  constructor
  · intro hc
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont (fun t ht => ?_)
    linarith [(abs_le.mp (hbound t ht)).1]
  · intro hc
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont (fun t ht => ?_)
    linarith [(abs_le.mp (hbound t ht)).2]

/-- Positive depth at every instant after the initial contact. -/
def StaysInside (P : W → ℝ) (γ₁ γ₂ γ₃ : ℝ → W) (d x : ℝ) : Prop :=
  (∀ t ∈ Ioc 0 (d*(5/4-x)), 0 < P (γ₁ t)) ∧
  (∀ t ∈ Icc 0 (d/4), 0 < P (γ₂ t)) ∧
  (∀ t ∈ Icc 0 (d/4), 0 < P (γ₃ t))

/-- For an inlet trajectory the signed distance rises and then falls.
Hence the sign at the end decides survival. The same computation gives
the expansion at the threshold r(y). -/
theorem survival_of_curves {γ₁ γ₂ γ₃ : ℝ → W} {X Y : W → W} {f x y : ℝ}
    (h₁ : ObservedLeg P γ₁ X z (d*(5/4-x)) A L f)
    (h₂ : ObservedLeg P γ₂ (-Y) z (d/4) A L (-(y*f)))
    (h₃ : ObservedLeg P γ₃ (-X) z (d/4) A L (-f))
    (hz : γ₁ 0 = z) (ha : γ₂ 0 = γ₁ (d*(5/4-x))) (hb : γ₃ 0 = γ₂ (d/4))
    (hd : 0 < d) (hA : 0 ≤ A) (hL : 0 ≤ L) (hx : x ∈ Icc (0:ℝ) (5/4))
    (hp : 0 ≤ P z) (hy : 1 ≤ y) (hs : L*(7/4*A)*d < f) :
    (StaysInside P γ₁ γ₂ γ₃ d x ↔ 0 < P (γ₃ (d/4))) ∧
    |P (γ₃ (d/4))-P z-d*f*(inletThreshold y-x)| ≤ 7/4*(L*(7/4*A))*d^2 := by
  have h0 : ‖γ₁ 0-z‖ ≤ A*0 := by simp [hz]
  have hm := mul_nonneg hd.le (sub_nonneg.mpr hx.2)
  have h1 : ‖γ₂ 0-z‖ ≤ A*(0+d*(5/4-x)) := by
    rw [ha]
    exact h₁.travel h0 _ ⟨hm,le_rfl⟩
  have h2 : ‖γ₃ 0-z‖ ≤ A*(0+d*(5/4-x)+d/4) := by
    rw [hb]
    exact h₂.travel h1 _ ⟨by positivity,le_rfl⟩
  have hdx := mul_nonneg hd.le hx.1
  have hf : 0 < f := lt_of_le_of_lt (by positivity) hs
  have hi := (h₁.trend (d := d) h0 hA hL (by linarith)).1 hs
  have hj := (h₂.trend (d := d) h1 hA hL (by linarith)).2
    (by linarith [mul_le_mul_of_nonneg_right hy hf.le])
  have hk := (h₃.trend (d := d) h2 hA hL (by linarith)).2 (by linarith)
  have hend : d/4 ∈ Icc 0 (d/4) := ⟨by positivity,le_rfl⟩
  constructor
  · refine ⟨fun h => h.2.2 _ hend, fun h => ?_⟩
    have hlast (t : ℝ) (ht : t ∈ Icc 0 (d/4)) : 0 < P (γ₃ t) :=
      h.trans_le (hk.antitoneOn ht hend ht.2)
    refine ⟨?_,?_,hlast⟩
    · intro t ht
      have hi' : P (γ₁ 0) < P (γ₁ t) := hi ⟨le_rfl,hm⟩ (Ioc_subset_Icc_self ht) ht.1
      rw [hz] at hi'
      exact hp.trans_lt hi'
    · intro t ht
      have hm' := hlast 0 ⟨le_rfl,hend.1⟩
      rw [hb] at hm'
      exact hm'.trans_le (hj.antitoneOn ht hend ht.2)
  · have he := (ThreeLegs.of_curves h₁ h₂ h₃ hz ha hb hd hA hL hx).error hd
      (by positivity) hx
    unfold inletThreshold
    convert he using 2
    ring

/-- The retained-slice hypothesis follows from actual characteristic
arcs wherever the frozen integrand is nonzero. -/
theorem RetainedSlice.of_curves {X Y : W → W} {f y K : ℝ}
    (hd : 0 < d) (hA : 0 ≤ A) (hK : 0 ≤ K) (hy : 1 ≤ y) (hz : P z = 0)
    (hs : K*(7/4*A)*d < f) (hB : 7/4*(K*(7/4*A)) ≤ B*f)
    (hkeep : MeasurableSet keep) (he : keep ⊆ Ioc (0:ℝ) (5/4))
    (hU : MeasureTheory.Integrable U) (hV : MeasureTheory.Integrable V)
    (hM : ∀ x, |U x| ≤ M) (hL : ∀ x ∈ keep, |V x - U x| ≤ L*d)
    (hc : ∀ x ∈ Ioc (0:ℝ) (5/4), U x ≠ 0 → ∃ γ₁ γ₂ γ₃ : ℝ → W,
      ObservedLeg P γ₁ X z (d*(5/4-x)) A K f ∧
      ObservedLeg P γ₂ (-Y) z (d/4) A K (-(y*f)) ∧
      ObservedLeg P γ₃ (-X) z (d/4) A K (-f) ∧
      γ₁ 0 = z ∧ γ₂ 0 = γ₁ (d*(5/4-x)) ∧ γ₃ 0 = γ₂ (d/4) ∧
      (x ∈ keep ↔ StaysInside P γ₁ γ₂ γ₃ d x)) :
    RetainedSlice d B L M (inletThreshold y) keep U V := by
  refine ⟨hkeep,he,hU,hV,hM,hL,?_⟩
  intro x hx hu
  obtain ⟨γ₁,γ₂,γ₃,h₁,h₂,h₃,h0,ha,hb,hk⟩ := hc x hx hu
  obtain ⟨hsurv, herr⟩ := survival_of_curves h₁ h₂ h₃ h0 ha hb hd hA hK
    (Ioc_subset_Icc_self hx) hz.ge hy hs
  rw [hz, sub_zero] at herr
  exact ⟨f, P (γ₃ (d/4)), lt_of_le_of_lt (by positivity) hs,
    herr.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _)), hk.trans hsurv⟩

/-- The complementary labels require no positivity assumption on the
normal speed. Their frozen test value is zero. -/
theorem RetainedSlice.inactive (hkeep : MeasurableSet keep) (he : keep ⊆ Ioc (0:ℝ) (5/4))
    (hu : U = 0) (hV : MeasureTheory.Integrable V)
    (hM : 0 ≤ M) (hL : ∀ x ∈ keep, |V x| ≤ L*d) : RetainedSlice d B L M r keep U V := by
  subst U
  refine ⟨hkeep,he, MeasureTheory.integrable_zero _ _ _,hV,?_,?_,?_⟩
  · simpa
  · simpa using hL
  · simp

/-- Near the active subarc a particle already inside cannot exit in
the next cycle. Here x = 0, and r(y) ≥ 1/2 dominates the depth error. -/
theorem old_particle_stays {γ₁ γ₂ γ₃ : ℝ → W} {X Y : W → W} {f y : ℝ}
    (h₁ : ObservedLeg P γ₁ X z (d*(5/4-0)) A L f)
    (h₂ : ObservedLeg P γ₂ (-Y) z (d/4) A L (-(y*f)))
    (h₃ : ObservedLeg P γ₃ (-X) z (d/4) A L (-f))
    (hz : γ₁ 0 = z) (ha : γ₂ 0 = γ₁ (d*(5/4-0))) (hb : γ₃ 0 = γ₂ (d/4))
    (hd : 0 < d) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hp : 0 < P z) (hy : y ∈ Icc (1:ℝ) 2) (hs : 7/4*(L*(7/4*A))*d < f/2) :
    StaysInside P γ₁ γ₂ γ₃ d 0 := by
  have hs' : L*(7/4*A)*d < f := by
    linarith [show 0 ≤ L*(7/4*A)*d by positivity]
  have hf : 0 < f := lt_of_le_of_lt (by positivity) hs'
  obtain ⟨hsurv, herr⟩ := survival_of_curves h₁ h₂ h₃ hz ha hb hd hA hL
    ⟨le_rfl, by norm_num⟩ hp.le hy.1 hs'
  have hr : 1/2 ≤ inletThreshold y := by unfold inletThreshold; linarith [hy.2]
  apply hsurv.mpr
  linarith [(abs_le.mp herr).1, mul_lt_mul_of_pos_left hs hd,
    mul_le_mul_of_nonneg_left hr (mul_pos hd hf).le]

end Survival

end LocalizedBoundary
