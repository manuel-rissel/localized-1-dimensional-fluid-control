module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Limit
public import FlowAnalysis.GlobalVectorCalculus
public import FlowAnalysis.VortexTransport

/-! # Curl of the averaged stress in the shrinking lens argument

Interchanging the two factors in the convolution lets us differentiate the
mixed stress. After pairing with a locally integrable annihilator we can
therefore use the information about individual pairs of vortex centres.
-/

@[expose] public noncomputable section
namespace Planar.Overlap
open Set Filter MeasureTheory FlowAnalysis Concentration Periodization
open PhysicalStress (stressDivergence mixedStress)
open GlobalVectorCalculus (planarCurl)
open scoped ContDiff Topology Pointwise
variable {s t : ℝ} {n : Plane} {φ H : Plane → ℝ}
set_option maxHeartbeats 950000

private theorem swap {q : Plane → ℝ} (hi : LocallyIntegrable H volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hq : Continuous q) (hk : HasCompactSupport q) :
    (∫ x, H x * (∫ y, φ y * q (x-y))) = ∫ y, φ y * ∫ x, H x * q (x-y) := by
  let K := tsupport q + tsupport φ
  have hK : IsCompact K := IsCompact.add hk hc
  have hu : Integrable (K.indicator H) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hi.integrableOn_isCompact hK)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hq
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hb := (hu.mul_prod hφi).mul_bdd
    (hq.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    (Eventually.of_forall (fun p : Plane × Plane => hM (p.1-p.2)))
  have hd : Integrable (fun p : Plane × Plane => H p.1 * (φ p.2 * q (p.1-p.2)))
      (volume.prod volume) := by
    refine hb.congr (Eventually.of_forall ?_)
    rintro ⟨x,y⟩
    change K.indicator H x * φ y * q (x-y) = H x * (φ y * q (x-y))
    by_cases hy : φ y = 0
    · simp [hy]
    by_cases hx : q (x-y) = 0
    · simp [hx]
    have hm : x ∈ K := ⟨x-y,subset_tsupport q hx,y,subset_tsupport φ hy,sub_add_cancel x y⟩
    rw [indicator_of_mem hm,mul_assoc]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hd]
  simp_rw [mul_left_comm (H _) (φ _)]

private theorem word_curl {F : Entry → Plane → ℝ} (h : ∀ j, ContDiff ℝ ∞ (F j)) (x : Plane) :
    planarCurl (stressDivergence F) x =
      (directionalWord [(1,0),(1,0)] (F .ne) x + directionalWord [(0,1),(1,0)] (F .ee) x) -
      (directionalWord [(1,0),(0,1)] (F .nn) x + directionalWord [(0,1),(0,1)] (F .ne) x) :=
  congrArg₂ (· - ·)
    (congrFun (PhysicalStress.directionalWord_stressDivergence_second h [(1,0)]) x)
    (congrFun (PhysicalStress.directionalWord_stressDivergence_first h [(0,1)]) x)

private theorem smooth_mixed (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) :
    ContDiff ℝ ∞ (mixed s n t j) := by
  have hu : ContDiff ℝ ∞ (fun x => Cutoff.smallW s (x - t • n)) :=
    (Cutoff.smallW_contDiff s).comp (contDiff_id.sub contDiff_const)
  have hv : ContDiff ℝ ∞ (fun x => Cutoff.smallW s (x + t • n)) :=
    (Cutoff.smallW_contDiff s).comp (contDiff_id.add contDiff_const)
  exact VortexTransport.mixedStress_contDiff hu hv j

private theorem smooth_kernel (s : ℝ) (n : Plane) (t : ℝ) (j : Entry) :
    ContDiff ℝ ∞ (kernel s n t j) :=
  (smooth_mixed s n t j).neg.div_const _

private theorem kernel_compact (hn : sq n = 1) (s t : ℝ) (j : Entry) :
    HasCompactSupport (kernel s n t j) :=
  hasCompactSupport_of_support_bound (kernel_support hn s t j)

private theorem word_integral (hn : sq n = 1) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (s t : ℝ) (j : Entry) (vs : List Plane) (x : Plane) :
    directionalWord vs (average s n t φ j) x =
      ∫ y, φ y * directionalWord vs (kernel s n t j) (x-y) := by
  have he : average s n t φ j = testConvolution (kernel s n t j) φ volume := by
    funext z
    change (∫ y, φ (z-y) * kernel s n t j y) = ∫ y, kernel s n t j (z-y) * φ y
    rw [← integral_sub_left_eq_self (fun y => φ (z-y) * kernel s n t j y) volume z]
    simp only [sub_sub_self,mul_comm (φ _)]
  rw [he,directionalWord_testConvolution (kernel_compact hn s t j)
    (smooth_kernel s n t j) (hφ.integrable_of_hasCompactSupport hc)]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem average_curl (hn : sq n = 1) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (s t : ℝ) (x : Plane) :
    planarCurl (stressDivergence (average s n t φ)) x =
      ∫ y, φ y * planarCurl (stressDivergence (kernel s n t)) (x-y) := by
  have hi (j : Entry) (vs : List Plane) : Integrable
      (fun y => φ y * directionalWord vs (kernel s n t j) (x-y)) :=
    (hφ.continuous.mul ((contDiff_directionalWord (smooth_kernel s n t j) vs).continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hc.mul_right
  rw [word_curl (average_smooth hn hc hφ s t)]
  simp_rw [word_curl (smooth_kernel s n t),word_integral hn hφ.continuous hc,
    mul_sub,mul_add]
  rw [← integral_add (hi .ne [(1,0),(1,0)]) (hi .ee [(0,1),(1,0)]),
    ← integral_add (hi .nn [(1,0),(0,1)]) (hi .ne [(0,1),(0,1)])]
  exact (integral_sub ((hi .ne [(1,0),(1,0)]).add (hi .ee [(0,1),(1,0)]))
      ((hi .nn [(1,0),(0,1)]).add (hi .ne [(0,1),(0,1)]))).symm

private theorem word_shift {f : Plane → ℝ} (a : ℝ) (y : Plane) (vs : List Plane)
    (hf : ContDiff ℝ ∞ f) :
    directionalWord vs (fun x => f (x-y) * a) =
      fun x => directionalWord vs f (x-y) * a := by
  have hh : ContDiff ℝ ∞ (fun x => f (x-y)) := hf.comp (contDiff_id.sub contDiff_const)
  have he : ∀ (g : Plane → ℝ) (ds : List Plane),
      directionalWord ds (fun x => g (x-y)) = fun x => directionalWord ds g (x-y) := by
    intro g ds
    induction ds generalizing g with
    | nil => rfl
    | cons d ds ih =>
      simp only [directionalWord, fderiv_comp_sub]
      exact ih (fun x => fderiv ℝ g x d)
  exact (directionalWord_smul_const hh a vs).trans (by rw [he]; rfl)

theorem kernel_pair (s : ℝ) (n : Plane) (t : ℝ) (x y : Plane) :
    planarCurl (stressDivergence (kernel s n t)) (x-y) =
      planarCurl (stressDivergence (mixedStress
        (fun z => Cutoff.smallW s (z - (y + t • n)))
        (fun z => Cutoff.smallW s (z - (y - t • n))))) x *
        (-(2 * t^2 * mass s n t)⁻¹) := by
  let F := mixedStress (fun z => Cutoff.smallW s (z - (y + t • n)))
    (fun z => Cutoff.smallW s (z - (y - t • n)))
  let a := -(2 * t^2 * mass s n t)⁻¹
  have hF (j) : F j = fun z => mixed s n t j (z-y) := funext fun z =>
    (mixed_translated s n t j z y).symm
  have hs (j) : ContDiff ℝ ∞ (F j) := by
    rw [hF]
    exact (smooth_mixed s n t j).comp (contDiff_id.sub contDiff_const)
  have he (j) (vs : List Plane) :
      directionalWord vs (kernel s n t j) (x-y) = directionalWord vs (F j) x * a := by
    have h : kernel s n t j = fun z => mixed s n t j z * a := by
      funext z
      simp [a,kernel,div_eq_mul_inv]
    rw [h,show directionalWord vs (fun z => mixed s n t j z * a) =
        fun z => directionalWord vs (mixed s n t j) z * a from
        directionalWord_smul_const (smooth_mixed s n t j) a vs]
    have hi := word_shift 1 y vs (smooth_mixed s n t j)
    simp only [mul_one] at hi
    rw [hF,hi]
  change _ = planarCurl (stressDivergence F) x * a
  rw [word_curl (smooth_kernel s n t),word_curl hs]
  simp only [he,sub_mul,add_mul]

theorem average_annihilated (hn : sq n = 1) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hi : LocallyIntegrable H volume)
    (hp : ∀ y ∈ tsupport φ, (∫ x, H x * planarCurl (stressDivergence (mixedStress
      (fun z => Cutoff.smallW s (z - (y + t • n)))
      (fun z => Cutoff.smallW s (z - (y - t • n))))) x) = 0) :
    (∫ x, H x * planarCurl (stressDivergence (average s n t φ)) x) = 0 := by
  have hq := (GlobalVectorCalculus.planarCurl_contDiff
    (PhysicalStress.stressDivergence_contDiff (smooth_kernel s n t))).continuous
  have hk : HasCompactSupport (planarCurl (stressDivergence (kernel s n t))) := by
    apply hasCompactSupport_of_support_bound (B := radius s t)
    intro x hx
    by_contra hh
    have h (j : Entry) (vs : List Plane) :
        directionalWord vs (kernel s n t j) x = 0 :=
      by_contra fun h' => hh (support_bound_directionalWord (kernel_support hn s t j) vs x h')
    exact hx (by simp only [word_curl (smooth_kernel s n t),h,add_zero,sub_self])
  simp_rw [average_curl hn hφ hc]
  rw [swap hi hφ.continuous hc hq hk]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  change φ y * _ = (0 : ℝ)
  by_cases hy : y ∈ tsupport φ
  · simp_rw [kernel_pair, ← mul_assoc, integral_mul_const, hp y hy, zero_mul,mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]

end Planar.Overlap
