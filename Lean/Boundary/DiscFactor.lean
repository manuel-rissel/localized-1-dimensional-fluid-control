module
public import Boundary.RiemannMap
public import Mathlib.Topology.Piecewise

/-!
# A holomorphic factor of the inverse map

Dividing by the source coordinate removes the simple zero at the
centre. Only the modulus of this quotient needs a boundary value.
The maximum principle for the quotient and its reciprocal then forces
the quotient to be a constant phase.
-/

@[expose] public section
namespace LocalizedBoundary
open Metric Set Filter
open scoped Topology

private theorem disc_simple_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hgi : InjOn g (ball 0 1)) :
    deriv g 0 ≠ 0 := by
  have h₀ : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  let D := ball (0:ℂ) 1
  have ho : IsOpen (g '' D) := by
    rcases (hg.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball _ _).isPreconnected with ⟨c,hc⟩ | h
    · have hz : (2:ℂ)⁻¹ ∈ D := by
        rw [show D = ball 0 1 from rfl,mem_ball_zero_iff,norm_inv]
        norm_num
      exact False.elim ((inv_ne_zero (by norm_num : (2:ℂ) ≠ 0))
        (hgi hz h₀ ((hc _ hz).trans (hc _ h₀).symm)))
    · exact h D Subset.rfl isOpen_ball
  have hb := hgi.bijOn_image
  have hi := hb.invOn_invFunOn
  have hf := holomorphic_inverse isOpen_ball ho hg hb (hb.symm hi.symm) hi
  have hs := (hf.hasDerivAt (ho.mem_nhds (mem_image_of_mem g h₀))).comp 0
    (hg.hasDerivAt (isOpen_ball.mem_nhds h₀))
  have he := hs.unique ((hasDerivAt_id' (0:ℂ)).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem h₀).mono fun _ hx => hi.1 hx))
  intro hd
  simp [hd] at he

private theorem disc_norm_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (ht : ∀ z : ℂ, ‖z‖ = 1 →
      Tendsto (fun w => ‖f w‖) (𝓝[ball 0 1] z) (𝓝 1)) :
    ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ 1 := by
  classical
  let D := ball (0:ℂ) 1
  let F := D.piecewise (fun w => ‖f w‖) (fun _ => (1:ℝ))
  have hb (a : ℂ) (ha : a ∈ frontier D) : ‖a‖ = 1 ∧ F a = 1 := by
    have he : ‖a‖ = 1 := by
      simpa [D,frontier_ball _ one_ne_zero,mem_sphere] using ha
    exact ⟨he,piecewise_eq_of_notMem _ _ _ (fun hm =>
      he.not_lt (mem_ball_zero_iff.mp hm))⟩
  have hc : ContinuousOn F (closedBall 0 1) := by
    refine ContinuousOn.piecewise' ?_ ?_ (hf.continuousOn.norm.mono inter_subset_right)
      continuousOn_const
    · intro a ha
      change Tendsto _ _ (𝓝 (F a))
      rw [(hb a ha.2).2]
      exact (ht a (hb a ha.2).1).mono_left (nhdsWithin_mono _ inter_subset_right)
    · intro a ha
      change Tendsto _ _ (𝓝 (F a))
      rw [(hb a ha.2).2]
      exact tendsto_const_nhds
  obtain ⟨a,ha,hmax⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) hc
  intro z hz
  have hz' : F z = ‖f z‖ := piecewise_eq_of_mem _ _ _ hz
  by_cases h : a ∈ D
  · have ha' : F a = ‖f a‖ := piecewise_eq_of_mem _ _ _ h
    have hfmax : IsMaxOn (norm ∘ f) D a := by
      intro w hw
      have hw' : F w = ‖f w‖ := piecewise_eq_of_mem _ _ _ hw
      exact hw'.symm.trans_le ((hmax (ball_subset_closedBall hw)).trans_eq ha')
    have he := Complex.eq_const_of_exists_max hf h hfmax
    have : (𝓝[D] (1:ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot,show D = ball 0 1 from rfl,
        closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
    have ht' : Tendsto (fun w => ‖f w‖) (𝓝[D] (1:ℂ)) (𝓝 ‖f a‖) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact congrArg norm (he hw).symm
    have he' : ‖f a‖ = 1 := tendsto_nhds_unique ht' (ht _ norm_one)
    exact (congrArg norm (he hz)).trans he' |>.le
  · have hbd : a ∈ frontier D := by
      rw [frontier,show D = ball 0 1 from rfl,closure_ball _ one_ne_zero,
        isOpen_ball.interior_eq]
      exact ⟨ha,h⟩
    exact hz'.symm.trans_le ((hmax (ball_subset_closedBall hz)).trans_eq (hb a hbd).2)

theorem factor_disc {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hgi : InjOn g (ball 0 1)) {A : ℂ → ℂ} (ha : DifferentiableOn ℂ A (ball 0 1))
    (ht : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun w => ‖g w - g 0‖ * Real.exp (-(A w).re))
      (𝓝[ball 0 1] z) (𝓝 1)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, (g z - g 0) * Complex.exp (-A z) = c * z := by
  let F (w : ℂ) := dslope g 0 w * Complex.exp (-A w)
  have h₀ : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hf : DifferentiableOn ℂ F (ball 0 1) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h₀)).mpr hg).mul ha.neg.cexp
  have he (z : ℂ) : (g z - g 0) * Complex.exp (-A z) = F z * z := by
    have h := sub_smul_dslope g 0 z
    rw [sub_zero,smul_eq_mul] at h
    rw [← h]
    unfold F
    ring
  have hn (z : ℂ) (hz : z ∈ ball 0 1) : F z ≠ 0 := by
    by_cases h : z = 0
    · subst z
      exact mul_ne_zero (by rw [dslope_same]; exact disc_simple_zero hg hgi)
        (Complex.exp_ne_zero _)
    · intro hF
      have hn := mul_ne_zero (sub_ne_zero.mpr fun e => h (hgi hz h₀ e))
        (Complex.exp_ne_zero (-A z))
      exact hn (by rw [he,hF,zero_mul])
  have ht' (z : ℂ) (hz : ‖z‖ = 1) :
      Tendsto (fun w => ‖F w‖) (𝓝[ball 0 1] z) (𝓝 1) := by
    have ht₁ : Tendsto (fun w : ℂ => ‖w‖) (𝓝[ball 0 1] z) (𝓝 1) :=
      hz ▸ (continuousAt_id.norm.tendsto.mono_left nhdsWithin_le_nhds)
    have h := (ht z hz).div ht₁ one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [ht₁.eventually_ne one_ne_zero] with w hw
    change ‖g w - g 0‖ * Real.exp (-(A w).re) / ‖w‖ = ‖F w‖
    rw [← Complex.neg_re,← Complex.norm_exp,← norm_mul,he,norm_mul,
      mul_div_cancel_right₀ _ hw]
  have h₁ := disc_norm_bound hf ht' 0 h₀
  have hi := disc_norm_bound (hf.inv hn) (fun z hz => by
    simpa using (ht' z hz).inv₀ one_ne_zero) 0 h₀
  have h₂ : 1 ≤ ‖F 0‖ := by
    rw [Pi.inv_apply,norm_inv,inv_le_one₀ (norm_pos_iff.mpr (hn 0 h₀))] at hi
    exact hi
  have hm : IsMaxOn (norm ∘ F) (ball 0 1) 0 :=
    fun z hz => (disc_norm_bound hf ht' z hz).trans h₂
  have hc := Complex.eq_const_of_exists_max hf h₀ hm
  exact ⟨F 0,le_antisymm h₁ h₂,fun z hz => (he z).trans (congrArg (· * z) (hc hz))⟩

end LocalizedBoundary
