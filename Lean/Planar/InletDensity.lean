module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Separation by inlet averages

The time variable here is the time of entry s = S − t. The slice is
extended by zero outside its entrance domain. First generate separated
amplitudes by differentiation. A countable family of smooth
functions of the ratio localizes the spatial test to arbitrary rational
subintervals. This replaces polynomial approximation in the separation step
and uses only the strict ordering of the ratio. The continuity of each
admissible slice explains why a trace with full topological support suffices.
-/

@[expose] public section
noncomputable section
namespace Planar.Inlet
open Set MeasureTheory Filter
open scoped Topology ContDiff

def threshold (κ : ℝ) (R : ℝ → ℝ) (y : ℝ) : ℝ := 1 - κ * R y

/-- The displacement average. -/
def effective (κ : ℝ) (R φ : ℝ → ℝ) (a : ℝ × ℝ → ℝ) (s y : ℝ) : ℝ :=
  φ y / threshold κ R y * ∫ x in (0 : ℝ)..threshold κ R y, a (s,x)

/-- Smooth amplitudes supported in the open time and displacement rectangle. -/
def Amplitude (S : ℝ) (a : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ Ioo 0 S ×ˢ Ioo 0 3

variable {κ S L : ℝ} {R φ : ℝ → ℝ}

/-- The derivative in the displacement variable generates a product of
a smooth time factor and any smooth function of the inlet ratio. -/
theorem separated (hk : 0 < κ)
    (hb : ∀ y ∈ Ioo 0 L, threshold κ R y ∈ Icc (1/2 : ℝ) (3/2))
    (φ : ℝ → ℝ) {ζ Q : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hz : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ioo 0 S) (hQ : ContDiff ℝ ∞ Q) :
    ∃ a, Amplitude S a ∧ ∀ s, ∀ y ∈ Ioo 0 L, effective κ R φ a s y = ζ s * φ y * Q (R y) := by
  have hsub : Icc (1/2:ℝ) (3/2) ⊆ Ioo (1/4:ℝ) 2 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  obtain ⟨χ,hχ,_,hχs,hχv⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc hsub
  let P := fun x : ℝ => χ x * x * Q ((1-x)/κ)
  have hP : ContDiff ℝ ∞ P :=
    (hχ.mul contDiff_id).mul (hQ.comp ((contDiff_const.sub contDiff_id).div_const κ))
  have hd : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.mp hP).2
  have hK : tsupport (deriv P) ⊆ Icc (1/4:ℝ) 2 := by
    apply tsupport_deriv_subset.trans
    apply closure_minimal _ isClosed_Icc
    intro x hx
    apply Ioo_subset_Icc_self
    rw [← hχs]
    exact fun h => hx (by simp [P,h])
  let a := fun z : ℝ × ℝ => ζ z.1 * deriv P z.2
  have ha : ContDiff ℝ ∞ a := (hζ.comp contDiff_fst).mul (hd.comp contDiff_snd)
  have hts : tsupport a ⊆ tsupport ζ ×ˢ Icc (1/4:ℝ) 2 := by
    apply closure_minimal _ ((isClosed_tsupport _).prod isClosed_Icc)
    intro z h
    exact ⟨subset_tsupport ζ (show ζ z.1 ≠ 0 from fun he => h (by simp [a,he])),
      hK (subset_tsupport (deriv P) (show deriv P z.2 ≠ 0 from fun he => h (by simp [a,he])))⟩
  refine ⟨a,⟨ha,(IsCompact.prod hz isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (Set.prod_mono hs (Icc_subset_Ioo (by norm_num) (by norm_num)))⟩,?_⟩
  intro s y hy
  have he : (1 - threshold κ R y)/κ = R y := by
    unfold threshold
    field_simp
    ring
  have hr : 0 < threshold κ R y := lt_of_lt_of_le (by norm_num) (hb y hy).1
  have hi := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := threshold κ R y)
    (fun t _ => hP.differentiable (by simp) t) (hd.continuous.intervalIntegrable _ _)
  simp only [effective,a]
  rw [intervalIntegral.integral_const_mul,hi]
  simp only [P,(hχv _).mp (hb y hy),he,one_mul,mul_zero,zero_mul,sub_zero]
  field_simp

/-- A smooth test on the ratio coordinate. The interval can be oriented
in either direction. -/
def probe (R : ℝ → ℝ) (a b : ℝ) (x : ℝ) :=
  expNegInvGlue ((x - R a) * (R b - x))

theorem probe_smooth (R : ℝ → ℝ) (a b : ℝ) : ContDiff ℝ ∞ (probe R a b) :=
  expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))

theorem probe_bound (R : ℝ → ℝ) (a b x : ℝ) : ‖probe R a b x‖ ≤ 1 := by
  unfold probe
  rw [Real.norm_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by linarith)))

theorem probe_support (hr : StrictMonoOn R (Ioo 0 L) ∨ StrictAntiOn R (Ioo 0 L))
    {a b y : ℝ} (ha : a ∈ Ioo 0 L) (hb : b ∈ Ioo 0 L) (hab : a < b)
    (hy : y ∈ Ioo 0 L) : probe R a b (R y) ≠ 0 ↔ y ∈ Ioo a b := by
  rw [probe,Ne,expNegInvGlue.zero_iff_nonpos,not_le,mul_pos_iff]
  simp only [sub_pos,sub_neg,mem_Ioo]
  rcases hr with hr | hr
  · rw [hr.lt_iff_lt ha hy,hr.lt_iff_lt hy hb,hr.lt_iff_lt hy ha,hr.lt_iff_lt hb hy]
    exact ⟨Or.rec id (fun h => (hab.not_ge (h.2.trans h.1).le).elim), Or.inl⟩
  · rw [hr.lt_iff_gt ha hy,hr.lt_iff_gt hy hb,hr.lt_iff_gt hy ha,hr.lt_iff_gt hb hy]
    exact ⟨Or.rec (fun h => (hab.not_ge (h.2.trans h.1).le).elim) id, Or.inr⟩

/-- A sign-definite neighbourhood is detected by one test from a
countable family. A time-dependent exceptional set can therefore be
chosen independently of the point on the slice. -/
theorem nonpos_of_probe (hr : StrictMonoOn R (Ioo 0 L) ∨ StrictAntiOn R (Ioo 0 L))
    {F : ℝ → ℝ} {y : ℝ} (hy : y ∈ Ioo 0 L) (hc : ContinuousAt F y)
    (hh : ∀ a b : ℚ,
      IntegrableOn (fun x => F x * probe R a b (R x)) (Ioo 0 L) ∧
      (∫ x in Ioo 0 L, F x * probe R a b (R x)) = 0) : F y ≤ 0 := by
  by_contra! hpos
  have hN : Ioo 0 L ∩ {x | 0 < F x} ∈ 𝓝 y :=
    inter_mem (isOpen_Ioo.mem_nhds hy) (hc.eventually (lt_mem_nhds hpos))
  obtain ⟨u,v,h,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨a,hua,hay⟩ := exists_rat_btwn h.1
  obtain ⟨b,hyb,hbv⟩ := exists_rat_btwn h.2
  have ha := (hsub (show (a:ℝ) ∈ Ioo u v from ⟨hua,hay.trans h.2⟩)).1
  have hb := (hsub (show (b:ℝ) ∈ Ioo u v from ⟨h.1.trans hyb,hbv⟩)).1
  have hab := hay.trans hyb
  let g := fun x => F x * probe R a b (R x)
  have hg (x : ℝ) (hx : x ∈ Ioo (a:ℝ) b) : 0 < g x := by
    obtain ⟨hi,hf⟩ := hsub (show x ∈ Ioo u v from ⟨hua.trans hx.1,hx.2.trans hbv⟩)
    exact mul_pos hf (lt_of_le_of_ne (expNegInvGlue.nonneg _)
      ((probe_support hr ha hb hab hi).mpr hx).symm)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 L)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_cases h : x ∈ Ioo (a:ℝ) b
    · exact (hg x h).le
    · have hz := not_not.mp (mt (probe_support hr ha hb hab hx).mp h)
      simp [g,hz]
  have hp : 0 < ∫ x in Ioo 0 L, g x := by
    rw [integral_pos_iff_support_of_nonneg_ae hn (hh a b).1]
    have hs : Ioo (a:ℝ) b ⊆ Function.support g := fun x hx => (hg x hx).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo ha.1.le hb.2.le)]
    exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)
  exact hp.ne (hh a b).2.symm

theorem zero_of_probe (hr : StrictMonoOn R (Ioo 0 L) ∨ StrictAntiOn R (Ioo 0 L))
    {F : ℝ → ℝ} {y : ℝ} (hy : y ∈ Ioo 0 L) (hc : ContinuousAt F y)
    (hh : ∀ a b : ℚ,
      IntegrableOn (fun x => F x * probe R a b (R x)) (Ioo 0 L) ∧
      (∫ x in Ioo 0 L, F x * probe R a b (R x)) = 0) : F y = 0 := by
  apply le_antisymm (nonpos_of_probe hr hy hc hh)
  apply neg_nonpos.mp
  refine nonpos_of_probe (F := fun x => -F x) (y := y) hr hy hc.neg ?_
  intro a b
  simp only [neg_mul]
  exact ⟨(hh a b).1.neg,by rw [integral_neg,(hh a b).2,neg_zero]⟩

/-- Annihilation of all smooth effective inlet traces after the coordinate
change. The Jacobian is included in the test F. -/
def Annihilates (κ S L : ℝ) (R φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a, Amplitude S a →
    (∫ s in Ioo 0 S, ∫ y in Ioo 0 L, F s y * effective κ R φ a s y) = 0

def rectangle (S L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 S)).prod (volume.restrict (Ioo 0 L))

/-- Vary the time factor and apply the fundamental lemma of the calculus
of variations. Each ratio probe gives a scalar equality at almost all
times. -/
theorem probe_zero_ae (hk : 0 < κ)
    (hb : ∀ y ∈ Ioo 0 L, threshold κ R y ∈ Icc (1/2 : ℝ) (3/2))
    (hm : Measurable R) {F : ℝ → ℝ → ℝ}
    (hi : Integrable (fun z : ℝ × ℝ => F z.1 z.2 * φ z.2) (rectangle S L))
    (hann : Annihilates κ S L R φ F) (a b : ℚ) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 S),
      IntegrableOn (fun y => F s y * φ y * probe R a b (R y)) (Ioo 0 L) ∧
      (∫ y in Ioo 0 L, F s y * φ y * probe R a b (R y)) = 0 := by
  let G := fun z : ℝ × ℝ => F z.1 z.2 * φ z.2 * probe R a b (R z.2)
  have hG : Integrable G ((volume.restrict (Ioo 0 S)).prod (volume.restrict (Ioo 0 L))) :=
    hi.mul_bdd (((probe_smooth R a b).continuous.measurable.comp
      (hm.comp measurable_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun z => probe_bound R a b (R z.2))
  let H := fun s => ∫ y in Ioo 0 L, G (s,y)
  have hH : IntegrableOn H (Ioo 0 S) := hG.integral_prod_left
  have hv : ∀ᵐ s ∂volume.restrict (Ioo 0 S), s ∈ Ioo 0 S → H s = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hH.locallyIntegrable.locallyIntegrableOn _)
    intro ζ hζ hz hs
    obtain ⟨A,hA,he⟩ := separated hk hb φ hζ hz hs (probe_smooth R a b)
    refine Eq.trans (integral_congr_ae ?_) (hann A hA)
    filter_upwards with s
    rw [smul_eq_mul]
    unfold H
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    dsimp [G]
    rw [he s y hy]
    ring
  filter_upwards [hG.prod_right_ae,hv,ae_restrict_mem measurableSet_Ioo] with s hs h hy
  exact ⟨hs,h hy⟩

/-- The full-support step on an open slice. The trace may vanish on a
set of positive measure. -/
theorem remove_trace (hφ : tsupport φ = Icc 0 L) {D : Set ℝ}
    (ho : IsOpen D) (hd : D ⊆ Ioo 0 L) {g : ℝ → ℝ}
    (hc : ContinuousOn g D) (hz : ∀ x ∈ D, g x * φ x = 0) :
    ∀ y ∈ D, g y = 0 := by
  intro y hy
  by_contra hn
  have ht : y ∈ closure (Function.support φ) :=
    (show y ∈ tsupport φ by rw [hφ]; exact Ioo_subset_Icc_self (hd hy))
  have hu : D ∩ Function.support g ∈ 𝓝 y :=
    inter_mem (ho.mem_nhds hy)
      ((hc.continuousAt (ho.mem_nhds hy)).eventually (eventually_ne_nhds hn))
  obtain ⟨x,⟨hx,hg⟩,hp⟩ := mem_closure_iff_nhds.mp ht _ hu
  exact (mul_ne_zero hg hp) (hz x hx)

/-- Sufficiency of the separation condition after passage to entrance coordinates.
The projected test F includes the positive entrance Jacobian. Its
representatives need only be continuous in the spatial variable for
almost every time, and only on the open portion D s of the slice. -/
theorem slice_separation (hk : 0 < κ)
    (hb : ∀ y ∈ Ioo 0 L, threshold κ R y ∈ Icc (1/2 : ℝ) (3/2))
    (hm : Measurable R) (hr : StrictMonoOn R (Ioo 0 L) ∨ StrictAntiOn R (Ioo 0 L))
    (hφ : Continuous φ) (hs : tsupport φ = Icc 0 L)
    {F : ℝ → ℝ → ℝ}
    (hi : Integrable (fun z : ℝ × ℝ => F z.1 z.2 * φ z.2) (rectangle S L))
    (D : ℝ → Set ℝ)
    (hD : ∀ᵐ s ∂volume.restrict (Ioo 0 S),
      IsOpen (D s) ∧ D s ⊆ Ioo 0 L ∧ ContinuousOn (F s) (D s))
    (hann : Annihilates κ S L R φ F) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 S), ∀ y ∈ D s, F s y = 0 := by
  have hh := ae_all_iff.mpr (fun a => ae_all_iff.mpr (probe_zero_ae hk hb hm hi hann a))
  filter_upwards [hh,hD] with s hp hds
  obtain ⟨ho,hd,hc⟩ := hds
  apply remove_trace hs ho hd hc
  intro y hy
  exact zero_of_probe (F := fun x => F s x * φ x) hr (hd hy)
    ((hc.continuousAt (ho.mem_nhds hy)).mul hφ.continuousAt) hp

end Planar.Inlet
