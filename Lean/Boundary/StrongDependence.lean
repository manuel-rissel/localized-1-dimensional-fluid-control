module
public import Boundary.CausalEnergy
public import Boundary.RestrictCurl
public import Boundary.TransportStability
public import Boundary.VelocityLady

/-!
# Causal stability in the strong norm

At a fixed initial velocity the difference of the two curls starts at zero.
Reconstruction bounds both velocity factors in the mixed term by the curl
difference. The coefficient of its square therefore depends only on the
reference vorticity. Restricting the comparison to the current interval
keeps the forcing error causal.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter

variable {Ω Γ : Set Plane} {ν K T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- Apply Grönwall on each initial interval, freezing the accumulated error
at its right endpoint. Only the exponential factor uses the full interval. -/
private theorem causal_comparison {E a f m : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ContinuousOn E (Icc 0 T)) (ha : IntegrableOn a (Icc 0 T)) (ha₀ : ∀ r, 0 ≤ a r)
    (hf : IntegrableOn f (Icc 0 T)) (hf₀ : ∀ r, 0 ≤ f r)
    (hm : IntegrableOn m (Icc 0 T)) (hm₀ : ∀ᵐ r ∂τ, C * m r ≤ a r * E r)
    (hb : ∀ s ∈ Icc 0 T, E s ≤ C * ((∫ r in Ioc 0 s, f r) + ∫ r in Ioc 0 s, m r))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    E t ≤ Real.exp (∫ r in Icc 0 T, a r) * C * ∫ r in Ioc 0 t, f r := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [mul_assoc]
  have hle : (∫ r in (0:ℝ)..t, a r) ≤ ∫ r in Icc 0 T, a r := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_mono_set ha (Eventually.of_forall ha₀)
      (Eventually.of_forall (Ioc_subset_Icc_self.trans sub))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle)
    (mul_nonneg hc (integral_nonneg hf₀)))
  refine gronwall_majorant (he.mono sub) (ha.mono_set sub) (Eventually.of_forall ha₀)
    (fun s hs => ?_) t ⟨ht.1,le_rfl⟩
  have sub' : Ioc (0:ℝ) s ⊆ Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (sub hs).2)
  apply (hb s (sub hs)).trans
  rw [mul_add,intervalIntegral.integral_of_le hs.1,← integral_const_mul C m]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (hf.mono_set (Ioc_subset_Icc_self.trans sub)) (Eventually.of_forall hf₀)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))) hc
  · exact integral_mono_ae ((hm.mono_set sub').const_mul C)
      ((ha.mul_continuousOn he isCompact_Icc).mono_set sub')
      (ae_restrict_of_ae_restrict_of_subset sub' hm₀)

namespace CurlPath
variable {x : X Ω} {F G : ℝ → H Ω}
    {a : EnergyVelocity Ω ν T (val Ω x) F} {b : EnergyVelocity Ω ν T (val Ω x) G}

/-- The difference estimate on an arbitrary initial interval. -/
private theorem from_zero (p : CurlPath a) (q : CurlPath b)
    (h : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖p.z s - q.z s‖^2 ≤ curlConstant Ω K ν *
      ((∫ r in Ioc 0 s, ‖F r - G r‖^2) +
        ∫ r in Ioc 0 s, Free.mixed (a.w-b.w) (fun t => (scalarFour (q.z t))^2) r) := by
  obtain ⟨a',_,hw,p',hz,_⟩ := p.restrict_time hs.2
  obtain ⟨b',_,hw',q',hz',_⟩ := q.restrict_time hs.2
  have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
    (show Icc (0:ℝ) s ⊆ Icc 0 T from Icc_subset_Icc_right hs.2)
  have h₀ : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.1⟩
  have hd := p'.difference q' h l hν (hf.mono_measure hμ) (hg.mono_measure hμ) 0 h₀
  rw [← p'.value 0 h₀ x a'.initial.symm,← q'.value 0 h₀ x b'.initial.symm,sub_self,
    norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_add,hz,hz',hw,hw',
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

private theorem four_integral (q : CurlPath b) {M : ℝ}
    (hm : (∫ t in Icc 0 T, (scalarFour (q.z t))^4) ≤ M) :
    (∫ t in Icc 0 T, (scalarFour (q.z t))^2) ≤ (∫ _ in Icc 0 T, (1 : ℝ)) + M := by
  let Z (t : ℝ) := (scalarFour (q.z t))^2
  have hi : Integrable Z τ := q.four_memLp.integrable (by norm_num)
  have hj : Integrable (fun t => (Z t)^2) τ := q.four_memLp.integrable_sq
  have hb := integral_mono hi ((integrable_const (1 : ℝ)).add hj) (fun t => by
    change Z t ≤ 1 + (Z t)^2
    nlinarith only [sq_nonneg (Z t - 1),sq_nonneg (Z t)])
  rw [integral_add' (integrable_const (1 : ℝ)) hj] at hb
  simp only [Z, ← pow_mul] at hb
  exact hb.trans (add_le_add le_rfl hm)

end CurlPath

/-- At fixed viscosity and initial velocity, only the reference force needs
an a priori bound. Forces that agree up to time t yield equal curls at t. -/
theorem Domain.strong_dependence (h : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T)
    (x : X Ω) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : ℝ → H Ω, MemLp F 2 τ → MemLp G 2 τ →
      (∫ t in Icc 0 T, ‖G t‖^2) ≤ R →
      ∀ (a : EnergyVelocity Ω ν T (val Ω x) F) (b : EnergyVelocity Ω ν T (val Ω x) G)
        (p : CurlPath a) (q : CurlPath b) (t : ℝ), t ∈ Icc 0 T →
        ‖p.z t - q.z t‖^2 ≤ C * ∫ s in Ioc (0:ℝ) t, ‖F s - G s‖^2 := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  obtain ⟨M,_,hM⟩ := h.uniform_four hν hT x R hR
  let C := curlConstant Ω K ν
  let D := C * ‖(reconstruction h.curl_bijective).toContinuousLinearMap‖^2
  have hc : 0 ≤ C := curlConstant_nonneg _ _ _
  have hd : 0 ≤ D := mul_nonneg hc (sq_nonneg _)
  refine ⟨Real.exp (D * ((∫ _ in Icc 0 T, (1:ℝ)) + M)) * C,
    mul_nonneg (Real.exp_pos _).le hc,?_⟩
  intro F G hf hg hG a b p q t ht
  let A (r : ℝ) := D * (scalarFour (q.z r))^2
  have ha : IntegrableOn A (Icc 0 T) := (q.four_memLp.integrable (by norm_num)).const_mul D
  have hi : IntegrableOn (fun r => ‖F r - G r‖^2) (Icc 0 T) :=
    (hf.sub hg).integrable_norm_pow (by norm_num)
  refine (causal_comparison hc ((p.continuous.sub q.continuous).norm.pow 2) ha
    (fun _ => mul_nonneg hd (sq_nonneg _)) hi (fun _ => sq_nonneg _)
    (q.mixed_integrable a) (p.mixed_control q h hc) (p.from_zero q h l hν hf hg) t ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hc
  apply Real.exp_le_exp.mpr
  unfold A
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (q.four_integral (hM G hg hG b q)) hd

end LocalizedBoundary
