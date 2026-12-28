module
public import SingleControl.ConeAnnihilator
public import Boundary.GreenFormula
public import Boundary.WallDepth

/-! # Divergence bounds for the square of a smooth velocity -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {u : Plane → Vec} {Y : Plane → Plane}
  {c : Chart Ω Γ} {j : H1 Ω} {M : ℝ}

theorem derivative_ae (h : Domain Ω Γ) (hu : ContDiff ℝ ∞ u)
    (he : ⇑(j.val 0) =ᵐ[volume.restrict Ω] u) (i : Fin 2) :
    ⇑(j.val i.succ) =ᵐ[volume.restrict Ω] fun x => fderiv ℝ u x (axis i) := by
  obtain ⟨k,hk,hd⟩ := h.smooth_jet hu
  have h₀ : j.val 0 = k.val 0 := Lp.ext (he.trans hk.symm)
  have h₁ : j.val - k.val = 0 := jet_zero h.isOpen ((H1 Ω).sub_mem j.property k.property)
    (sub_eq_zero.mpr h₀)
  have hh : j = k := Subtype.ext (sub_eq_zero.mp h₁)
  exact hh ▸ hd i

theorem div_continuous (hy : ContDiff ℝ ∞ Y) : Continuous (Green.div Y) :=
  let h := hy.continuous_fderiv (by simp)
  ((h.clm_apply continuous_const).fst).add ((h.clm_apply continuous_const).snd)

theorem div_square (hu : ContDiff ℝ ∞ u) (hy : ContDiff ℝ ∞ Y) (x : Plane) :
    Green.div (fun z => ‖u z‖^2 • Y z) x =
      ‖u x‖^2 * Green.div Y x +
      2 * ⟪u x,fderiv ℝ u x (axis 0)⟫_ℝ * (Y x).1 +
      2 * ⟪u x,fderiv ℝ u x (axis 1)⟫_ℝ * (Y x).2 := by
  have hd := ((hu.differentiable (by simp) x).hasFDerivAt.norm_sq.smul
    (hy.differentiable (by simp) x).hasFDerivAt).fderiv
  change Green.div ((fun z => ‖u z‖^2) • Y) x = _
  simp [Green.div,hd,axis,two_smul]
  ring

private theorem mixed_term {s : ℝ} (hs : |s| ≤ M) (a b : Vec) :
    2 * ⟪a,b⟫_ℝ * s ≤ M * (‖a‖^2 + ‖b‖^2) := by
  have hM := (abs_nonneg s).trans hs
  calc
    _ ≤ |2 * ⟪a,b⟫_ℝ * s| := le_abs_self _
    _ ≤ 2 * (‖a‖ * ‖b‖) * M := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm a b) (by norm_num)) hs (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_comm _ M]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a‖-‖b‖)]) hM

theorem div_square_bound (hu : ContDiff ℝ ∞ u) (hy : ContDiff ℝ ∞ Y) (x : Plane)
    (h₀ : ‖Y x‖ ≤ M) (h₁ : Green.div Y x ≤ M) :
    Green.div (fun z => ‖u z‖^2 • Y z) x ≤ 3*M *
      (‖u x‖^2 + ‖fderiv ℝ u x (axis 0)‖^2 + ‖fderiv ℝ u x (axis 1)‖^2) := by
  rw [div_square hu hy]
  have hM := (norm_nonneg _).trans h₀
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    (mixed_term ((norm_fst_le _).trans h₀) _ _))
    (mixed_term ((norm_snd_le _).trans h₀) _ _)).trans ?_
  nlinarith [mul_nonneg hM (sq_nonneg ‖fderiv ℝ u x (axis 0)‖),
    mul_nonneg hM (sq_nonneg ‖fderiv ℝ u x (axis 1)‖)]

theorem div_integral_bound (h : Domain Ω Γ) (hy : ContDiff ℝ ∞ Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : H1 Ω, ∀ u : Plane → Vec,
      ContDiff ℝ ∞ u → ⇑(j.val 0) =ᵐ[volume.restrict Ω] u →
      (∫ x in Ω, Green.div (fun z => ‖u z‖^2 • Y z) x) ≤ M * ‖j‖^2 := by
  have hk := h.bounded.isCompact_closure
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hy.continuous.continuousOn
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (div_continuous hy).continuousOn
  let L := max 0 (max A B)
  refine ⟨3*L,mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
  intro j u hu he
  let p (i : Fin 3) (x : Plane) := ‖j.val i x‖^2
  have hp (i : Fin 3) : IntegrableOn (p i) Ω :=
    (Lp.memLp (j.val i)).integrable_norm_pow (by norm_num)
  have hi : IntegrableOn (Green.div (fun z => ‖u z‖^2 • Y z)) (closure Ω) :=
    (div_continuous ((hu.norm_sq ℝ).smul hy)).continuousOn.integrableOn_compact hk
  refine (integral_mono_ae (hi.mono_set subset_closure)
    ((((hp 0).add (hp 1)).add (hp 2)).const_mul (3*L)) ?_).trans_eq ?_
  · filter_upwards [he,derivative_ae h hu he 0,derivative_ae h hu he 1,
      ae_restrict_mem h.isOpen.measurableSet] with x hu₀ hu₁ hu₂ hx
    change j.val 1 x = _ at hu₁
    change j.val 2 x = _ at hu₂
    simp only [Pi.add_apply,p,hu₀,hu₁,hu₂]
    exact div_square_bound hu hy x
      ((hA x (subset_closure hx)).trans ((le_max_left A B).trans (le_max_right 0 _)))
      ((le_abs_self _).trans ((hB x (subset_closure hx)).trans
        ((le_max_right A B).trans (le_max_right 0 _))))
  · rw [integral_const_mul,integral_add' ((hp 0).add (hp 1)) (hp 2),
      integral_add' (hp 0) (hp 1)]
    change _ = 3*L*‖j.val‖^2
    rw [norm_jet_sq]
    simp only [Lp.norm_sq_eq_integral_norm_sq,p]
end SingleControl.Cone.Rough
