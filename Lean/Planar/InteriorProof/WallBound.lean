module

public import Planar.InteriorProof.WallSurjectivity

/-!
# The angular trace estimate

Use the nonvanishing gradient of the torsion potential to choose a
smooth transversal of one sign. Apply the divergence formula to this
transversal times the squared norm of a smooth velocity. The volume
terms are bounded by its Sobolev jet.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane}

theorem WallGeometry.transversal (G : WallGeometry Ω) (dom : Domain Ω Γ) :
    ∃ (Y : Plane → Plane) (c : ℝ), ContDiff ℝ ∞ Y ∧ 0 < c ∧ ∀ t : WallParameter,
      c ≤ Transit.area (Y (G.γ t.val)) (deriv G.γ t.val) := by
  obtain ⟨u,hu,hw,_,_,hn⟩ := dom.torsion
  let Y (x : Plane) := (fderiv ℝ u x (1,0), fderiv ℝ u x (0,1))
  have hy : ContDiff ℝ ∞ Y :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).prodMk
      ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  let b (t : WallParameter) := Transit.area (Y (G.γ t.val)) (deriv G.γ t.val)
  have hc : Continuous b := by
    have h : Continuous (fun t : WallParameter => deriv G.γ t.val) :=
      (G.regular.continuous_deriv le_rfl).comp continuous_subtype_val
    have k : Continuous (fun t : WallParameter => Y (G.γ t.val)) :=
      hy.continuous.comp (G.regular.continuous.comp continuous_subtype_val)
    exact (k.fst.mul h.snd).sub (h.fst.mul k.snd)
  have hzero (t : WallParameter) : b t ≠ 0 := by
    intro h
    have h0 : G.normalDerivative u t = 0 := by
      unfold WallGeometry.normalDerivative
      apply (div_eq_zero_iff.mpr <| Or.inl ·)
      simp [Transit.dot,Extension.field]
      unfold b Transit.area Y at h
      dsimp at h
      linarith
    have hs := G.normal_sq hu hw t
    rw [h0,Arc.turn_norm] at hs
    exact hn _ (G.onWall _) (norm_eq_zero.mp (by nlinarith))
  let : PreconnectedSpace WallParameter := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨d,_,hd⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  rcases lt_or_gt_of_ne (hzero a) with hneg|hpos
  · have h : b d < 0 := by
      by_contra! he
      obtain ⟨t,ht⟩ := intermediate_value_univ a d hc (show (0:ℝ) ∈ Icc (b a) (b d) from
        ⟨hneg.le,he⟩)
      exact hzero t ht
    refine ⟨-Y,-b d,hy.neg,neg_pos.mpr h,fun t => ?_⟩
    have hh : b t ≤ b d := hd (mem_univ t)
    simp only [b,Transit.area,Pi.neg_apply,Prod.fst_neg,Prod.snd_neg] at hh ⊢
    linarith
  exact ⟨Y,b a,hy,hpos,fun t => ha (mem_univ t)⟩

private theorem div_cont {Y : Plane → Plane} (hy : ContDiff ℝ ∞ Y) :
    Continuous (Green.div Y) := by
  have h := (hy.fderiv_right (m := ∞) (by simp)).continuous
  exact (h.clm_apply continuous_const).fst.add (h.clm_apply continuous_const).snd

private theorem inner_mul_bound {a C : ℝ} (ha : |a| ≤ C) (x y : Vec) :
    2 * ⟪x,y⟫_ℝ * a ≤ C * (‖x‖^2 + ‖y‖^2) := by
  have hc := (abs_nonneg a).trans ha
  calc
    _ ≤ |2 * ⟪x,y⟫_ℝ * a| := le_abs_self _
    _ = |a| * (2 * |⟪x,y⟫_ℝ|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]
    _ ≤ C * (‖x‖^2 + ‖y‖^2) := by
      apply mul_le_mul ha _ (by positivity) hc
      nlinarith [abs_real_inner_le_norm x y,sq_nonneg (‖x‖-‖y‖)]

private theorem div_bound {V : Plane → Vec} {Y : Plane → Plane}
    (hv : ContDiff ℝ ∞ V) (hy : ContDiff ℝ ∞ Y) (x : Plane)
    {C : ℝ} (hc : 0 ≤ C) (hy' : ‖Y x‖ ≤ C) (hd : ‖Green.div Y x‖ ≤ C) :
    Green.div (fun y => ‖V y‖^2 • Y y) x ≤ 3*C *
      (‖V x‖^2 + ‖fderiv ℝ V x (axis 0)‖^2 + ‖fderiv ℝ V x (axis 1)‖^2) := by
  have h := ((hv.differentiable (by simp) x).hasFDerivAt.norm_sq.smul
    (hy.differentiable (by simp) x).hasFDerivAt).fderiv
  have h1 := inner_mul_bound ((norm_fst_le (Y x)).trans hy') (V x) (fderiv ℝ V x (1,0))
  have h2 := inner_mul_bound ((norm_snd_le (Y x)).trans hy') (V x) (fderiv ℝ V x (0,1))
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self (Green.div Y x)).trans hd) (sq_nonneg ‖V x‖)
  unfold Green.div at h3 ⊢
  erw [h]
  simp [axis]
  linarith [mul_nonneg hc (sq_nonneg ‖fderiv ℝ V x (1,0)‖),
    mul_nonneg hc (sq_nonneg ‖fderiv ℝ V x (0,1)‖)]

theorem WallGeometry.trace_bound (G : WallGeometry Ω) (dom : Domain Ω Γ)
    (hf : WallFlux Ω G.γ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ A : Background Ω,
      (∫ t : WallParameter, ‖A.V (G.γ t.val)‖^2 ∂angularMeasure) ≤ M * ‖A.j‖^2 := by
  obtain ⟨Y,c,hy,hc,ht⟩ := G.transversal dom
  have hk := dom.bounded.isCompact_closure
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hy.continuous.continuousOn
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (div_cont hy).continuousOn
  let C := max 0 (max B L)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨3*C/c,by positivity,fun A => ?_⟩
  let X (x : Plane) := ‖A.V x‖^2 • Y x
  have hx : ContDiff ℝ ∞ X := (A.smooth.norm_sq ℝ).smul hy
  let E (x : Plane) := ‖A.j.val 0 x‖^2 + ‖A.j.val 1 x‖^2 + ‖A.j.val 2 x‖^2
  have hi (i : Fin 3) : Integrable (fun x => ‖A.j.val i x‖^2) (volume.restrict Ω) :=
    (Lp.memLp _).integrable_norm_pow (by norm_num)
  have he : (∫ x in Ω, E x) = ‖A.j‖^2 := by
    change _ = ‖A.j.val‖^2
    simp only [E,norm_jet_sq,Lp.norm_sq_eq_integral_norm_sq]
    rw [← integral_add (hi 0) (hi 1)]
    exact integral_add ((hi 0).add (hi 1)) (hi 2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c,← integral_const_mul,← he,
    ← integral_const_mul]
  calc
    _ ≤ ∫ t : WallParameter, Transit.area (X (G.γ t.val)) (deriv G.γ t.val) ∂angularMeasure := by
      have hγ : Continuous (fun t : WallParameter => G.γ t.val) :=
        G.regular.continuous.comp continuous_subtype_val
      have hγ' : Continuous (fun t : WallParameter => deriv G.γ t.val) :=
        (G.regular.continuous_deriv le_rfl).comp continuous_subtype_val
      have hX := hx.continuous.comp hγ
      apply integral_mono_of_nonneg
      · filter_upwards with t
        positivity
      · exact ((hX.fst.mul hγ'.snd).sub (hγ'.fst.mul hX.snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      filter_upwards with t
      have h := mul_le_mul_of_nonneg_right (ht t) (sq_nonneg ‖A.V (G.γ t.val)‖)
      simp [Transit.area,X] at h ⊢
      linarith
    _ ≤ _ := by
      rw [← hf X hx]
      have hix : IntegrableOn (Green.div X) Ω :=
        ((div_cont hx).continuousOn.integrableOn_compact hk).mono_set subset_closure
      apply integral_mono_ae hix ((((hi 0).add (hi 1)).add (hi 2)).const_mul _)
      filter_upwards [A.value,A.grad 0,A.grad 1,ae_restrict_mem dom.isOpen.measurableSet]
        with x h0 h1 h2 hxΩ
      change A.j.val 1 x = _ at h1
      change A.j.val 2 x = _ at h2
      dsimp only [Pi.add_apply]
      rw [h0,h1,h2]
      exact div_bound A.smooth hy x hC ((hB _ (subset_closure hxΩ)).trans
        (le_max_of_le_right (le_max_left _ _))) ((hL _ (subset_closure hxΩ)).trans
        (le_max_of_le_right (le_max_right _ _)))

end Planar.Interior
