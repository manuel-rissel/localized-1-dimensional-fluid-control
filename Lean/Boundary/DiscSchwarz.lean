module
public import Boundary.DiscHomeomorph
public import Boundary.ExteriorBall

/-!
# A boundary Schwarz argument for nonsingularity

An exterior tangent disc gives a reciprocal map of the domain into the
unit disc. Normalize its composition with the Riemann map to vanish at
the origin. The Schwarz lemma then bounds the radial difference quotient
from below. Complex linearity passes to the boundary by continuity.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.DiscMap
open Set Filter Metric Spatial HalfPlane Complex
open scoped Topology ComplexConjugate

variable {Ω Γ : Set Plane} {d : DiscMap Ω} {f : ℂ → ℂ}

/-- The only analytic input is the existence of a continuously
differentiable extension of the interior parametrization. -/
def C1Extension (d : DiscMap Ω) : Prop :=
  ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ EqOn f d.g (ball 0 1)

private theorem radial_schwarz {g : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (closedBall 0 1))
    (h₀ : g 0 = 0) (h₁ : ‖g z‖ = 1) : ¬HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) z := by
  intro hd
  have ha : HasDerivAt (fun t : ℝ => (1-t) • z) ((-1 : ℝ) • z) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_sub 1).smul_const z
  have hb : HasDerivAt (fun t : ℝ => g ((1-t) • z)) 0 0 := by
    have hd' : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) ((1-(0:ℝ)) • z) := by simpa using hd
    exact hd'.comp_hasDerivAt 0 ha
  suffices h : (1:ℝ) ≤ ‖(0:ℂ)‖ by norm_num at h
  apply ge_of_tendsto hb.tendsto_slope_zero_right.norm
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with t ht ht'
  have ht₀ : 0 < t := ht
  have ht₁ : t < 1 := ht'
  have hr : ‖(1-t) • z‖ = 1-t := by
    rw [norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht₁)]
  have hl := Complex.norm_le_norm_of_mapsTo_ball hg hm h₀ (z := (1-t) • z)
    (by rw [hr]; linarith)
  rw [hr] at hl
  rw [zero_add,sub_zero,one_smul,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos ht₀,
    norm_sub_rev,le_inv_mul_iff₀ ht₀,mul_one]
  exact le_trans (by rw [h₁]; linarith) (norm_sub_norm_le _ _)

private def shift (a x : ℂ) := (x-a) / (1-conj a * x)

private theorem shift_den {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    1-conj a * x ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h : ‖conj a * x‖ < 1 := by
    rw [norm_mul,norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hx) ha
  rw [← he,norm_one] at h
  exact lt_irrefl _ h

private theorem shift_sq (a x : ℂ) :
    ‖1 - conj a * x‖ ^ 2 - ‖x - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,one_re,one_im,
    mul_re,mul_im,conj_re,conj_im]
  ring

private theorem shift_sphere {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ = 1) :
    ‖shift a x‖ = 1 := by
  have he := shift_sq a x
  rw [hx,one_pow,sub_self,mul_zero] at he
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp he)
  rw [shift,norm_div,← h,div_self (norm_ne_zero_iff.mpr (shift_den ha hx.le))]

private theorem shift_closed {a x : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    ‖shift a x‖ ≤ 1 := by
  have he := shift_sq a x
  have h₀ : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h₁ : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [shift,norm_div,div_le_one (norm_pos_iff.mpr (shift_den ha hx)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg h₀ h₁)

private theorem complex_linear (hf : ContDiff ℝ 1 f) (hg : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ = 1) (a : ℂ) : fderiv ℝ f z a = a * fderiv ℝ f z 1 := by
  have hv := hf.continuous_fderiv (by simp)
  have he : EqOn (fun x => fderiv ℝ f x a) (fun x => a * fderiv ℝ f x 1) (ball 0 1) := by
    intro x hx
    dsimp only
    rw [((hg x hx).differentiableAt (isOpen_ball.mem_nhds hx)).fderiv_restrictScalars ℝ]
    change fderiv ℂ f x a = a • fderiv ℂ f x 1
    rw [← map_smul,smul_eq_mul,mul_one]
  apply he.closure (hv.clm_apply continuous_const)
    (continuous_const.mul (hv.clm_apply continuous_const))
  rw [closure_ball _ one_ne_zero]
  exact mem_closedBall_zero_iff.mpr hz.le

/-- For a conformal map, a single exterior tangent disc at the image
of a boundary point rules out a zero derivative there. -/
theorem exterior_injective (hf : ContDiff ℝ 1 f) (hg : DifferentiableOn ℂ f (ball 0 1))
    {z b : ℂ} (hz : ‖z‖ = 1) (hr : 0 < ‖f z - b‖)
    (hb : ∀ x ∈ ball (0:ℂ) 1, ‖f z - b‖ < ‖f x - b‖) :
    Function.Injective (fderiv ℝ f z) := by
  let u (w : ℂ) := (f z - b) / (w - b)
  let a := u (f 0)
  let v := shift a ∘ u
  have hu (x : ℂ) (hx : x ∈ ball 0 1) : ‖u (f x)‖ < 1 := by
    dsimp only [u]
    rw [norm_div,div_lt_one (hr.trans (hb x hx))]
    exact hb x hx
  have ha : ‖a‖ < 1 := hu 0 (mem_ball_self zero_lt_one)
  have hz' : ‖u (f z)‖ = 1 := by simp only [u,div_self (norm_pos_iff.mp hr),norm_one]
  have hv (w : ℂ) (hw : 0 < ‖w-b‖) (hw' : ‖u w‖ ≤ 1) : DifferentiableAt ℂ v w := by
    have hd : DifferentiableAt ℂ u w :=
      (differentiableAt_const (f z-b)).div (differentiableAt_id.sub_const b) (norm_pos_iff.mp hw)
    exact (hd.sub_const a).div
      ((differentiableAt_const (1:ℂ)).sub (hd.const_mul (conj a))) (shift_den ha hw')
  have hvf : DifferentiableOn ℂ (v ∘ f) (ball 0 1) := by
    intro x hx
    exact (hv _ (hr.trans (hb x hx)) (hu x hx).le).comp_differentiableWithinAt x (hg x hx)
  have hm : MapsTo (v ∘ f) (ball 0 1) (closedBall 0 1) :=
    fun x hx => mem_closedBall_zero_iff.mpr (shift_closed ha (hu x hx).le)
  have h₀ : (v ∘ f) 0 = 0 := by simp only [v,Function.comp_apply,shift,a,sub_self,zero_div]
  have h₁ : ‖(v ∘ f) z‖ = 1 := shift_sphere ha hz'
  have hn : fderiv ℝ f z 1 ≠ 0 := by
    intro he
    have he' : fderiv ℝ f z = 0 := by
      ext1 x
      rw [complex_linear hf hg hz,he,mul_zero]
      rfl
    have hdf := (hf.differentiable (by simp) z).hasFDerivAt
    rw [he'] at hdf
    apply radial_schwarz hz hvf hm h₀ h₁
    simpa using ((hv _ hr hz'.le).restrictScalars ℝ).hasFDerivAt.comp z hdf
  intro x y hxy
  rw [complex_linear hf hg hz x,complex_linear hf hg hz y] at hxy
  exact mul_right_cancel₀ hn hxy

theorem regularExtension (h : Domain Ω Γ) (hd : d.C1Extension) : d.RegularExtension := by
  obtain ⟨f,hf,ha⟩ := hd
  refine ⟨f,hf,ha,?_⟩
  intro z hz
  have hfr : plane (f z) ∈ frontier Ω :=
    circle_frontier h hf.continuous ha (mem_sphere_zero_iff_norm.mpr hz)
  obtain ⟨b,hr,hb⟩ := h.exteriorBall hfr
  rw [plane.symm_apply_apply] at hr hb
  apply exterior_injective hf (d.holo.congr (fun _ hx => ha hx)) hz hr
  intro x hx
  obtain ⟨w,hw,he⟩ := (d.bij.congr ha.symm).mapsTo hx
  rw [← he]
  exact hb w hw

end LocalizedBoundary.DiscMap
