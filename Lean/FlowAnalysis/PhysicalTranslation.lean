module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.PhysicalControlMomentum
public import FlowAnalysis.SobolevTranslation

@[expose] public section

/-!
# Actual physical translation and its ambient Sobolev isometry

Physical translation is `v(p-z)`.  On the full ambient Fourier Sobolev
space its operator is constructed by multiplying the actual Fourier
coefficients by the character `mFourier (-k) (toTorus z)`.  The character
has modulus one.  Conjugation by the already proved surjective weighted
Fourier isometry therefore gives a complex continuous linear isometry on
the ambient Sobolev space at every natural order.

The operator agrees with actual smooth physical translation, commutes
with the genuine Leray projection, and preserves the actual Haar momentum.
Its real restriction commutes directly with genuine time derivatives.
No extension from an unspecified dense domain or new PDE statement is used.
-/

noncomputable section

namespace FlowAnalysis.PhysicalTranslation

open Set RealSmoothSobolev TorusSobolev FourierLeray TorusFourier
open LocalTorusForcing Periodization PhysicalMean PhysicalControlMomentum

abbrev Plane := ℝ × ℝ

/-- Translation of the actual smooth periodic physical field. -/
def translate (z : Plane) : SmoothField →ₗ[ℝ] SmoothField where
  toFun v := ⟨fun p => (v : Plane → Plane) (p - z),
    (smooth v).comp (contDiff_id.sub contDiff_const), by
      intro p n
      change (v : Plane → Plane) (p + shift 1 n - z) = (v : Plane → Plane) (p - z)
      rw [show p + shift 1 n - z = (p - z) + shift 1 n by abel]
      exact periodic v (p - z) n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem translate_apply (z : Plane) (v : SmoothField) (p : Plane) :
    (translate z v : Plane → Plane) p = (v : Plane → Plane) (p - z) := rfl

@[simp] theorem translate_zero (v : SmoothField) : translate 0 v = v := by
  apply Subtype.ext
  funext p
  simp only [translate_apply, sub_zero]

theorem translate_comp (z w : Plane) (v : SmoothField) :
    translate z (translate w v) = translate (z + w) v := by
  apply Subtype.ext
  funext p
  change (v : Plane → Plane) (p - z - w) = (v : Plane → Plane) (p - (z + w))
  rw [sub_sub]

@[simp] theorem translate_neg (z : Plane) (v : SmoothField) :
    translate (-z) (translate z v) = v := by
  rw [translate_comp, neg_add_cancel, translate_zero]

@[simp] theorem translate_neg_right (z : Plane) (v : SmoothField) :
    translate z (translate (-z) v) = v := by
  rw [translate_comp, add_neg_cancel, translate_zero]

theorem translate_divergence (z : Plane) (v : SmoothField) (p : Plane) :
    PhysicalStress.divergence (translate z v : Plane → Plane) p =
      PhysicalStress.divergence (v : Plane → Plane) (p - z) := by
  change PhysicalStress.divergence (fun q => (v : Plane → Plane) (q - z)) p = _
  simpa only [sub_eq_add_neg] using
    VortexTransport.divergence_translate (v : Plane → Plane) (-z) p

/-- Physical translation and the pre-existing smooth quotient translation
give the identical genuine Sobolev element. -/
theorem realize_translate (m : ℕ) (z : Plane) (v : SmoothField) :
    realize m (translate z v) = SobolevTranslation.translateSobolev m
      (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) z := by
  have he : SobolevLens.ofPeriodicPlanar (translate z v) (smooth _) (periodic _) =
      SobolevTranslation.translateVector
        (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) z := by
    funext i
    apply Subtype.ext
    ext q
    obtain ⟨p, rfl⟩ := toTorus_surjective q
    fin_cases i <;> rfl
  change SmoothSobolev.ofSmoothVector m _ = SmoothSobolev.ofSmoothVector m _
  rw [he]

def phase (z : Plane) (k : Frequency) : ℂ :=
  UnitAddTorus.mFourier (-k) (toTorus z)

theorem phase_norm (z : Plane) (k : Frequency) : ‖phase z k‖ = 1 :=
  SobolevTranslation.mFourier_apply_norm (-k) (toTorus z)

@[simp] theorem phase_zero (k : Frequency) : phase 0 k = 1 := by
  have hz : toTorus (0 : Plane) = (0 : Torus) := by
    ext i
    fin_cases i <;> rfl
  rw [phase, hz]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.zero_apply,
    fourier_eval_zero, Finset.prod_const_one]

@[simp] theorem phase_frequency_zero (z : Plane) : phase z 0 = 1 := by
  simp only [phase, neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply]

theorem phase_add (z w : Plane) (k : Frequency) :
    phase (z + w) k = phase z k * phase w k := by
  have ht : toTorus (z + w) = toTorus z + toTorus w := by
    ext i
    fin_cases i
    · exact AddCircle.coe_add 1 z.1 w.1
    · exact AddCircle.coe_add 1 z.2 w.2
  unfold phase
  rw [ht]
  exact SobolevTranslation.mFourier_apply_add (-k) (toTorus z) (toTorus w)

theorem phase_memℓp (z : Plane) (u : FourierL2) :
    Memℓp (fun k => phase z k • u k) 2 := by
  apply memℓp_gen
  simpa only [norm_smul, phase_norm, one_mul] using
    (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)

def phaseLinear (z : Plane) : FourierL2 →ₗ[ℂ] FourierL2 where
  toFun u := ⟨fun k => phase z k • u k, phase_memℓp z u⟩
  map_add' u v := by
    apply lp.ext
    funext k
    exact smul_add (phase z k) (u k) (v k)
  map_smul' c u := by
    apply lp.ext
    funext k
    exact smul_comm (phase z k) c (u k)

@[simp] theorem phaseLinear_apply (z : Plane) (u : FourierL2) (k : Frequency) :
    phaseLinear z u k = phase z k • u k := rfl

theorem phaseLinear_norm (z : Plane) (u : FourierL2) : ‖phaseLinear z u‖ = ‖u‖ := by
  have h : ‖phaseLinear z u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [FourierTranspose.norm_sq_eq_tsum, FourierTranspose.norm_sq_eq_tsum]
    apply tsum_congr
    intro k
    simp only [phaseLinear_apply, norm_smul, phase_norm, one_mul]
  nlinarith [norm_nonneg (phaseLinear z u), norm_nonneg u]

def phaseIsometry (z : Plane) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toLinearMap := phaseLinear z
  norm_map' := phaseLinear_norm z

/-- The weighted Fourier coordinate is genuinely onto at natural orders. -/
def weightedEquiv (m : ℕ) : Sobolev (m : ℝ) ≃ₗᵢ[ℂ] FourierL2 :=
  LinearIsometryEquiv.ofSurjective (weightedIsometry (m : ℝ))
    (weighted_surjective (Nat.cast_nonneg m))

@[simp] theorem weightedEquiv_apply (m : ℕ) (h : Sobolev (m : ℝ)) :
    weightedEquiv m h = weighted (m : ℝ) h := rfl

def operatorIsometry (m : ℕ) (z : Plane) :
    Sobolev (m : ℝ) →ₗᵢ[ℂ] Sobolev (m : ℝ) :=
  (weightedEquiv m).symm.toLinearIsometry.comp
    ((phaseIsometry z).comp (weightedEquiv m).toLinearIsometry)

/-- Translation on the entire actual ambient Sobolev space. -/
def operator (m : ℕ) (z : Plane) : Sobolev (m : ℝ) →L[ℂ] Sobolev (m : ℝ) :=
  (operatorIsometry m z).toContinuousLinearMap

theorem operator_norm (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    ‖operator m z h‖ = ‖h‖ := (operatorIsometry m z).norm_map h

theorem weighted_operator (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    weighted (m : ℝ) (operator m z h) = phaseLinear z (weighted (m : ℝ) h) := by
  change weightedEquiv m ((weightedEquiv m).symm (phaseIsometry z (weightedEquiv m h))) = _
  rw [(weightedEquiv m).apply_symm_apply]
  rfl

/-- The multiplier formula is for the actual integral Fourier coefficients
of the actual underlying torus function. -/
theorem operator_fourier (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) (k : Frequency) :
    fourier (operator m z h).val k = phase z k • fourier h.val k := by
  have hw : (sobolevWeight (m : ℝ) k : ℂ) ≠ 0 := by
    exact_mod_cast (sobolevWeight_pos (m : ℝ) k).ne'
  have hk := congrArg (fun u : FourierL2 => u k) (weighted_operator m z h)
  change (sobolevWeight (m : ℝ) k : ℂ) • fourier (operator m z h).val k =
    phase z k • ((sobolevWeight (m : ℝ) k : ℂ) • fourier h.val k) at hk
  rw [smul_comm] at hk
  have hi := congrArg (fun v : Coefficient => (sobolevWeight (m : ℝ) k : ℂ)⁻¹ • v) hk
  simpa only [inv_smul_smul₀ hw] using hi

theorem operator_realize (m : ℕ) (z : Plane) (v : SmoothField) :
    operator m z (realize m v) = realize m (translate z v) := by
  rw [realize_translate]
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  rw [operator_fourier]
  exact (SobolevTranslation.vectorL2_translate_fourier
    (SobolevLens.ofPeriodicPlanar v (smooth v) (periodic v)) z k).symm

theorem norm_realize_translate (m : ℕ) (z : Plane) (v : SmoothField) :
    ‖realize m (translate z v)‖ = ‖realize m v‖ := by
  rw [← operator_realize, operator_norm]

@[simp] theorem operator_zero (m : ℕ) (h : Sobolev (m : ℝ)) : operator m 0 h = h := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  rw [operator_fourier, phase_zero, one_smul]

theorem operator_comp (m : ℕ) (z w : Plane) (h : Sobolev (m : ℝ)) :
    operator m z (operator m w h) = operator m (z + w) h := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  simp only [operator_fourier, phase_add, smul_smul]

@[simp] theorem operator_neg (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    operator m (-z) (operator m z h) = h := by
  rw [operator_comp, neg_add_cancel, operator_zero]

@[simp] theorem operator_neg_right (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    operator m z (operator m (-z) h) = h := by
  rw [operator_comp, add_neg_cancel, operator_zero]

theorem operator_projection (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    operator m z (projection (m : ℝ) h) = projection (m : ℝ) (operator m z h) := by
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  simp only [operator_fourier, projection_underlying, leray_coefficient, map_smul]

theorem operator_momentum (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    momentum m (operator m z h) = momentum m h := by
  simp only [momentum_apply, ← fourier_zero_eq_mean, operator_fourier,
    phase_frequency_zero, one_smul]

theorem translate_mean (z : Plane) (v : SmoothField) :
    physicalMean (translate z v : Plane → Plane) = physicalMean (v : Plane → Plane) := by
  apply physicalMean_eq_of_momentum_eq 0
  rw [← operator_realize, operator_momentum]

theorem operator_hasDerivAt (m : ℕ) (z : Plane) {u : ℝ → Sobolev (m : ℝ)}
    {udot : Sobolev (m : ℝ)} {t : ℝ} (hu : HasDerivAt u udot t) :
    HasDerivAt (fun s => operator m z (u s)) (operator m z udot) t :=
  ((operator m z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu

theorem operator_mem_space (m : ℕ) (z : Plane) {h : Sobolev (m : ℝ)}
    (hh : h ∈ RealSmoothSobolev.space m) :
    operator m z h ∈ RealSmoothSobolev.space m := by
  change h ∈ closure (Set.range (realize m)) at hh
  change operator m z h ∈ closure (Set.range (realize m))
  have hc := mem_closure_image (operator m z).continuous.continuousAt hh
  apply (closure_mono ?_) hc
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨translate z v, (operator_realize m z v).symm⟩

theorem operator_mem_space_iff (m : ℕ) (z : Plane) (h : Sobolev (m : ℝ)) :
    operator m z h ∈ RealSmoothSobolev.space m ↔ h ∈ RealSmoothSobolev.space m := by
  constructor
  · intro hh
    have hi := operator_mem_space m (-z) hh
    simpa only [operator_neg] using hi
  · exact operator_mem_space m z

end FlowAnalysis.PhysicalTranslation
