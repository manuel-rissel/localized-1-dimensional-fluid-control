module

public import Planar.Multiple.Packet
public import Boundary.StrongDependence

/-! # A common stability estimate with variable initial states -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

variable {x : X Ω} {G : ℝ → H Ω} {K : ℝ}
    {a : EnergyVelocity Ω ν T (val Ω x) F} {b : EnergyVelocity Ω ν T (val Ω y) G}

/- The two local estimates below adapt Boundary.StrongDependence
to different initial data. We keep the initial curl error throughout. -/
/-- The difference estimate on an arbitrary initial interval. -/
private theorem from_zero (p : CurlPath a) (q : CurlPath b)
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖p.z s - q.z s‖^2 ≤ ‖curl Ω x - curl Ω y‖^2 + curlConstant Ω K ν *
      ((∫ r in Ioc 0 s, ‖F r - G r‖^2) +
        ∫ r in Ioc 0 s, Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2) r) := by
  obtain ⟨a',_,hw,p',hz,_⟩ := p.restrict_time hs.2
  obtain ⟨b',_,hw',q',hz',_⟩ := q.restrict_time hs.2
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) s ⊆ Icc 0 T from Icc_subset_Icc_right hs.2)
  have h₀ : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.1⟩
  have hd := p'.difference q' h l hν (hf.mono_measure hμ) (hg.mono_measure hμ) 0 h₀
  rw [← p'.value 0 h₀ x a'.initial.symm,← q'.value 0 h₀ y b'.initial.symm,hz,hz',hw,hw',
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo] at hd
  exact hd

/-- The inverse curl controls the entire velocity difference, including
the kinetic factor appearing in the interpolation inequality. -/
private theorem mixed_control (p : CurlPath a) (q : CurlPath b)
    (h : Domain Ω Γ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᵐ r ∂τ, C * Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2) r ≤
      C * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2 *
        (scalarFour (q.z r))^2 * ‖p.z r - q.z r‖^2 := by
  let D := (reconstruction h.curl_bijective).toContinuousLinearMap
  filter_upwards [p.agrees,q.agrees] with r hp hq
  let u := a.w r - b.w r
  have hu : D (p.z r - q.z r) = u := by
    rw [hp,hq,← map_sub]
    exact reconstruction_curl h.curl_bijective _
  have hu' : ‖u‖ ≤ ‖D‖ * ‖p.z r - q.z r‖ :=
    (congrArg norm hu).symm.le.trans (D.le_opNorm _)
  refine le_trans (b := C * ((‖D‖ * ‖p.z r - q.z r‖)^2 * (scalarFour (q.z r))^2)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (norm_val_le Ω u) (norm_nonneg u)).trans
        (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hu' 2)) (sq_nonneg _)) hc
  · unfold D
    exact le_of_eq (by ring)


def multiplier (dom : Domain Ω Γ) (ν k : ℝ) (z : Scalar Ω) : ℝ :=
  curlConstant Ω k ν * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 *
    (scalarFour z)^2

theorem multiplier_nonneg (dom : Domain Ω Γ) (ν k : ℝ) (z : Scalar Ω) :
    0 ≤ multiplier dom ν k z :=
  mul_nonneg (mul_nonneg (curlConstant_nonneg _ _ _) (sq_nonneg _)) (sq_nonneg _)

theorem explicit_bound (dom : Domain Ω Γ) (hν : 0 < ν) (hg : MemLp G 2 τ) (q : CurlPath b)
    {k : ℝ} (l : VelocityInterpolation Ω k) (hf : MemLp F 2 τ) (p : CurlPath a)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖p.z t - q.z t‖^2 ≤ Real.exp (∫ r in Icc 0 T, multiplier dom ν k (q.z r)) *
      (‖curl Ω x - curl Ω y‖^2 + curlConstant Ω k ν * ∫ s in Ioc 0 t, ‖F s - G s‖^2) := by
  let C := curlConstant Ω k ν
  let D := C * ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2
  have hc : 0 ≤ C := curlConstant_nonneg _ _ _
  have hd : 0 ≤ D := mul_nonneg hc (sq_nonneg _)
  let A (r : ℝ) := D * (scalarFour (q.z r))^2
  have ha : IntegrableOn A (Icc 0 T) := (q.four_memLp.integrable (by norm_num)).const_mul D
  have ha₀ : ∀ r, 0 ≤ A r := fun _ => mul_nonneg hd (sq_nonneg _)
  have he := ((p.continuous.sub q.continuous).norm.pow 2)
  have hi : IntegrableOn (fun r => ‖F r - G r‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hle : (∫ r in (0:ℝ)..t, A r) ≤ ∫ r in Icc 0 T, A r := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set ha (Eventually.of_forall ha₀)
      (Eventually.of_forall (Ioc_subset_Icc_self.trans sub))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle)
    (add_nonneg (sq_nonneg _) (mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _))))
  refine gronwall_majorant (he.mono sub) (ha.mono_set sub) (Eventually.of_forall ha₀)
    (fun s hs => ?_) t ⟨ht.1,le_rfl⟩
  have sub' : Ioc (0:ℝ) s ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (sub hs).2)
  apply (from_zero p q dom l hν hf hg s (sub hs)).trans
  rw [mul_add,← add_assoc,intervalIntegral.integral_of_le hs.1]
  apply add_le_add
  · apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (hi.mono_set (Ioc_subset_Icc_self.trans sub)) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))) hc
  · rw [← integral_const_mul]
    exact integral_mono_ae (((q.mixed_integrable a).mono_set sub').const_mul C)
      ((ha.mul_continuousOn he isCompact_Icc).mono_set sub')
      (ae_restrict_of_ae_restrict_of_subset sub' (mixed_control p q dom hc))

/-- Joint continuous dependence on initial curl and forcing, relative
to the single fixed solution q. -/
theorem compare_paths (dom : Domain Ω Γ) (hν : 0 < ν) (hg : MemLp G 2 τ) (q : CurlPath b) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (x : X Ω) (F : ℝ → H Ω), MemLp F 2 τ →
      ∀ {a : EnergyVelocity Ω ν T (val Ω x) F} (p : CurlPath a) (t : ℝ), t ∈ Icc 0 T →
      ‖p.z t - q.z t‖^2 ≤ C * (‖curl Ω x - curl Ω y‖^2 +
        D * ∫ s in Ioc 0 t, ‖F s - G s‖^2) := by
  obtain ⟨k,⟨l⟩⟩ := dom.velocity_interpolation
  exact ⟨Real.exp (∫ r in Icc 0 T, multiplier dom ν k (q.z r)),curlConstant Ω k ν,
    (Real.exp_pos _).le,curlConstant_nonneg _ _ _,
    fun _ _ hf _ p t ht => explicit_bound dom hν hg q l hf p t ht⟩

end Planar.Interior.Multiple
