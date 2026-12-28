module
public import SingleControl.ForceFloorEnergy

/-! # Uniform decay of the advective flux on short free intervals -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

variable {M K : ℝ} {x : X Ω} {F : ℝ → H Ω}

def wind {u : H Ω} (a : EnergyVelocity Ω ν T u F) (t : ℝ) :=
  advect (a.w t) (curl Ω (a.w t))

theorem short_l1 {G : ℝ → H Ω} (hT : 0 < T) (hG : MemLp G 2 τ)
    (hm : (∫ t, ‖G t‖^2 ∂τ) ≤ M) :
    (∫ t, ‖G t‖ ∂τ) ≤ Real.sqrt T * (1 + M) := by
  have hs := Real.sqrt_pos.mpr hT
  have h := Real.sq_sqrt hT.le
  have hi : Integrable (fun t => ‖G t‖^2) τ := hG.integrable_norm_pow (by norm_num)
  have hj : (∫ t, Real.sqrt T * ‖G t‖ ∂τ) ≤ ∫ t, 1 + T * ‖G t‖^2 ∂τ := by
    apply integral_mono ((hG.integrable (by norm_num)).norm.const_mul _)
      ((integrable_const _).add (hi.const_mul _))
    intro t
    change Real.sqrt T * ‖G t‖ ≤ 1 + T * ‖G t‖^2
    nlinarith only [sq_nonneg (Real.sqrt T * ‖G t‖ - 1), mul_nonneg hT.le (sq_nonneg ‖G t‖),
      congrArg (fun r => r * ‖G t‖^2) h]
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hT.le, smul_eq_mul,
    mul_one, integral_const_mul] at hj
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc, ← sq, h, mul_add, mul_one]
  exact hj.trans (add_le_add_right (mul_le_mul_of_nonneg_left hm hT.le) _)

private theorem pointwise (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K)
    (u : X Ω) {G : H Ω} (hg : DirichletGraph (curl Ω u) G)
    (hz : ‖curl Ω u‖ ≤ M) :
    ‖advect u (curl Ω u)‖ ^ 2 ≤
      (K * ‖curl Ω‖ * (‖val Ω‖ * (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖ * M)) *
      (‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖ * M) *
      (ladyConstant * M)) * ‖G‖ := by
  have hm := (norm_nonneg _).trans hz
  have hl := l.nonneg
  have hc := ladyConstant_nonneg
  let L := (reconstruction dom.curl_bijective).toContinuousLinearMap
  have hu : ‖u‖ ≤ ‖L‖ * M := by
    have h := L.le_opNorm (curl Ω u)
    rw [show L (curl Ω u) = u from reconstruction_curl dom.curl_bijective u] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg L))
  have hv := ((val Ω).le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg (val Ω)))
  have hf : scalarFour (curl Ω u) ^ 2 ≤ ladyConstant * M * ‖G‖ := by
    apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
    rw [← pow_mul, mul_pow, mul_pow]
    exact hg.lady.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)) (sq_nonneg _))
  rw [mul_assoc _ (ladyConstant * M)]
  exact (advect_sq l u hg).trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hu (norm_nonneg _) (by positivity))
    hf (sq_nonneg _) (by positivity))

theorem wind_mem (hf : MemLp F 2 τ)
    {a : EnergyVelocity Ω ν T (val Ω x) F} (p : CurlPath a) : MemLp (wind a) 2 τ := by
  have h := (p.flux.add (p.dissipation.const_smul ν)).sub (hf.continuousLinearMap_comp (turnField Ω))
  refine h.ae_eq (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,curlFlux,wind]
  abel

theorem uniform_wind (dom : Domain Ω Γ) (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} (_ : 0 < T) {x : X Ω} {F : ℝ → H Ω},
      MemLp F 2 (volume.restrict (Icc (0:ℝ) T)) →
      ‖curl Ω x‖^2 + ν⁻¹ * (∫ t in Icc 0 T, ‖F t‖^2) ≤ M →
      ∀ {a : EnergyVelocity Ω ν T (val Ω x) F} (_ : CurlPath a),
        (∫ t in Icc 0 T, ‖wind a t‖^2) ≤ C * Real.sqrt T := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  have hl := l.nonneg
  have hc := ladyConstant_nonneg
  let U := ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖ * Real.sqrt M
  let B := K * ‖curl Ω‖ * (‖val Ω‖ * U) * U * (ladyConstant * Real.sqrt M)
  have hb : 0 ≤ B := by unfold B U; positivity
  refine ⟨B * (1 + M / ν), by positivity, ?_⟩
  intro T hT x F hf hm a p
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖p.z t‖^2 + ν * (∫ r in Ioc (0:ℝ) t, ‖p.G r‖^2) ≤ M := by
    have hs : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hi : (∫ r in Ioc 0 t, ‖F r‖^2) ≤ ∫ r in Icc 0 T, ‖F r‖^2 :=
      integral_mono_measure (Measure.restrict_mono_set _ hs)
        (Eventually.of_forall fun _ => sq_nonneg _) (hf.integrable_norm_pow (by norm_num))
    exact (p.causal_energy dom hν hf t ht).trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hν.le)) _).trans hm)
  have hd : (∫ t in Icc 0 T, ‖p.G t‖^2) ≤ M/ν := by
    rw [integral_Icc_eq_integral_Ioc,le_div_iff₀ hν,mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he T (right_mem_Icc.mpr hT.le))
  refine (integral_mono_ae ((wind_mem hf p).integrable_norm_pow (by norm_num))
    ((p.dissipation.integrable (by norm_num)).norm.const_mul B) ?_).trans ?_
  · filter_upwards [p.agrees,p.gradient,ae_restrict_mem measurableSet_Icc] with t ht hg ht'
    have hz : ‖p.z t‖^2 ≤ M := (le_add_of_nonneg_right
      (mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _))).trans (he t ht')
    rw [ht] at hz hg
    exact pointwise dom l (a.w t) hg (Real.le_sqrt_of_sq_le hz)
  · rw [integral_const_mul,mul_assoc B (1+_), mul_comm (1+_)]
    exact mul_le_mul_of_nonneg_left (short_l1 hT p.dissipation hd) hb

end SingleControl.ForceFloor
