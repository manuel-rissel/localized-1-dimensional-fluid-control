module
public import SingleControl.EnergyPropagator

/-! # The integral-gradient energy estimate along a smooth Euler path -/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution AngularExample Shifts
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1200000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {kind : Forcing}
  {W : Set (X Ω)} {o : Plane} {v : X Ω}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {j : X Ω →L[ℝ] V} {E : Submodule ℝ V}

variable {Y P : Motion Ω} {S s ε δ : ℝ} {M : ℝ → ℝ}

def Majorant (dom : Domain Ω Γ) (Y : Motion Ω) (S : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ Z ∈ valid dom,
    |⟪curlVelocity dom Z.1,curlVelocity dom (linearized (Y.q t) Z)⟫_ℝ| ≤
      M t * ‖curlVelocity dom Z.1‖^2

theorem young (hg : Majorant dom Y S M) (hs : s ∈ Icc 0 S)
    (hp : Approx dom Y s S P ε) (t : ℝ) (ht : t ∈ Icc s S) (hδ : 0 < δ) :
    2 * ⟪curlVelocity dom (P.q t).1,curlVelocity dom (P.r t)⟫_ℝ ≤
      (2*M t+δ) * ‖curlVelocity dom (P.q t).1‖^2 + δ * (‖curlVelocity dom‖*ε/δ)^2 := by
  have h := hp t ht
  have he := (abs_le.mp (hg t ⟨hs.1.trans ht.1,ht.2⟩ _ h.1)).1
  let R := defect 0 (Y.q t) (P.q t) (P.r t)
  have hR : ‖curlVelocity dom R‖ ≤ ‖curlVelocity dom‖*ε :=
    ((curlVelocity dom).le_opNorm _).trans (mul_le_mul_of_nonneg_left h.2.le (norm_nonneg _))
  have hd : P.r t = -linearized (Y.q t) (P.q t) - R := by
    unfold R
    rw [defect,zero_smul,zero_sub]
    abel
  have h₁ := (abs_le.mp ((abs_real_inner_le_norm (curlVelocity dom (P.q t).1)
    (curlVelocity dom R)).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _)))).1
  rw [hd,map_sub,map_neg,inner_sub_right,inner_neg_right]
  have hp' := mul_nonneg hδ.le
    (sq_nonneg (‖curlVelocity dom (P.q t).1‖-‖curlVelocity dom‖*ε/δ))
  have h₂ := congrArg (fun x => ‖curlVelocity dom (P.q t).1‖*x)
    (mul_div_cancel₀ (‖curlVelocity dom‖*ε) hδ.ne')
  nlinarith only [he,h₁,hp',h₂]

theorem approx_integral (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Majorant dom Y S M)
    (hs : s ∈ Icc 0 S) (hp : Approx dom Y s S P ε) (hδ : 0 < δ) :
    ‖curlVelocity dom (P.q S).1‖^2 ≤
      Real.exp (∫ t in s..S, (2*M t+δ)) *
        (‖curlVelocity dom (P.q s).1‖^2 + (‖curlVelocity dom‖*ε/δ)^2) := by
  let a := fun t => 2*M t+δ
  let d := (‖curlVelocity dom‖*ε/δ)^2
  let u := fun t => curlVelocity dom (P.q t).1
  let f (t : ℝ) := Real.exp (∫ r in t..S, a r) * (‖u t‖^2 + d)
  let g (t : ℝ) := Real.exp (∫ r in t..S, a r) *
    (2 * ⟪u t,curlVelocity dom (P.r t)⟫_ℝ - a t * (‖u t‖^2 + d))
  have ha : Continuous a := by unfold a; fun_prop
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hu : HasDerivAt u (curlVelocity dom (P.r t)) t :=
      (curlVelocity dom).hasFDerivAt.comp_hasDerivAt t (P.deriv t)
    have hi := intervalIntegral.integral_hasDerivAt_left (ha.intervalIntegrable t S)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    convert hi.exp.mul (hu.norm_sq.add_const d) using 1
    dsimp [g]
    ring
  have hm : AntitoneOn f (Icc s S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc s S)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ?_)
    apply le_trans (young hg hs hp t (interior_subset ht) hδ)
    unfold a u d
    nlinarith only [mul_nonneg (hn t) (sq_nonneg (‖curlVelocity dom‖*ε/δ))]
  have h := hm (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  simp only [f,intervalIntegral.integral_same,Real.exp_zero,one_mul] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

theorem bound_integral (h : Path dom Y S) (hs : s ∈ Icc 0 S)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Majorant dom Y S M) (v : X Ω) :
    ‖energy Ω (evolution h.rich hs v)‖ ≤ Real.exp (∫ t in s..S, M t) * ‖energy Ω v‖ := by
  obtain ⟨P,hP,hi,he⟩ := seq_response (response h.rich hs v)
  have hi' := ((curlVelocity dom).continuous.tendsto _).comp hi
  have he' := ((curlVelocity dom).continuous.tendsto _).comp he
  have ha (δ : ℝ) (hδ : 0 < δ) :
      ‖energy Ω (evolution h.rich hs v)‖^2 ≤
        Real.exp (2*(∫ t in s..S, M t)+(S-s)*δ) * ‖energy Ω v‖^2 := by
    have ht := ((hi'.norm.pow 2).add (((radius_limit.const_mul ‖curlVelocity dom‖).div_const δ).pow 2)).const_mul
      (Real.exp (∫ t in s..S, (2*M t+δ)))
    have hh := le_of_tendsto_of_tendsto' (he'.norm.pow 2) ht
      (fun n => approx_integral hM hn hg hs (hP n) hδ)
    rw [intervalIntegral.integral_add (show IntervalIntegrable (fun t => 2 * M t) volume s S from (show Continuous fun t => 2 * M t by fun_prop).intervalIntegrable s S)
      (show IntervalIntegrable (fun _ => δ) volume s S from intervalIntegrable_const),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
      smul_eq_mul] at hh
    simp only [mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,curlVelocity,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,reconstruction_curl] at hh
    exact hh
  have hc : Continuous (fun δ : ℝ => Real.exp (2*(∫ t in s..S, M t)+(S-s)*δ) * ‖energy Ω v‖^2) := by
    fun_prop
  have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds (x := ‖energy Ω (evolution h.rich hs v)‖^2)) (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    (eventually_mem_nhdsWithin.mono (fun δ hδ => ha δ hδ))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,← Real.exp_nat_mul]
  simpa only [mul_zero,add_zero,Nat.cast_ofNat] using hlim


theorem propagator_bound (h : Path dom Y S) (hs : s ∈ Icc 0 S)
    (hM : Continuous M) (hn : ∀ t, 0 ≤ M t) (hg : Majorant dom Y S M) (x : Solenoidal Ω) :
    ‖propagator h hs x‖ ≤ Real.exp (∫ t in s..S, M t) * ‖x‖ := by
  refine closure_minimal (s := range (energy Ω).toLinearMap)
    (t := {z : Solenoidal Ω | ‖propagator h hs z‖ ≤ Real.exp (∫ t in s..S, M t) * ‖z‖})
    ?_ (isClosed_le (propagator h hs).continuous.norm (continuous_const.mul continuous_norm))
    (dense_energy dom x)
  rintro _ ⟨v,rfl⟩
  change ‖propagator h hs (energy Ω v)‖ ≤ _
  rw [agreement]
  exact bound_integral h hs hM hn hg v

private theorem supnorm_continuous {A B : Type} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup B] {J : ℝ → C(A,B)} (hJ : Continuous J) :
    Continuous (fun t => ‖J t‖) := by
  exact hJ.norm

/-- The spatial supremum norm of the Jacobian is continuous in time. -/
theorem gradient_supremum (dom : Domain Ω Γ) {u : ℝ → Plane → Plane}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ∃ M : ℝ → ℝ, Continuous M ∧ ∀ t,
      IsLeast {a : ℝ | 0 ≤ a ∧ ∀ x ∈ closure Ω, ‖gradientOperator (u t) x‖ ≤ a} (M t) := by
  let F := Function.uncurry u
  have hf : Continuous (fderiv ℝ F) := hu.continuous_fderiv (by simp)
  let B := ContinuousLinearMap.inr ℝ ℝ Plane
  have he (t : ℝ) (x : Plane) : fderiv ℝ (u t) x = (fderiv ℝ F (t,x)).comp B := by
    have hd := (hu.differentiable (by simp) (t,x)).hasFDerivAt
    exact (hd.comp x ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))).fderiv
  have hc : Continuous (fun p : ℝ × Plane => gradientOperator (u p.1) p.2) := by
    simp only [gradientOperator,he,Prod.mk.eta]
    fun_prop
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp dom.bounded.isCompact_closure
  let J : ℝ → C(↥(closure Ω),Vec →L[ℝ] Vec) := fun t =>
    ⟨fun x => gradientOperator (u t) x, hc.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hJ : Continuous J := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hJ' := supnorm_continuous hJ
  refine ⟨fun t => ‖J t‖,hJ',fun t => ⟨⟨norm_nonneg (J t),fun x hx =>
    (J t).norm_coe_le_norm ⟨x,hx⟩⟩,?_⟩⟩
  intro a ha
  exact ((J t).norm_le ha.1).mpr (fun x => ha.2 _ x.property)

/-- Estimate on the full energy space with the integral of the spatial
Jacobian operator norm as exponent. -/
theorem sharp (h : Path dom Y S) (hs : s ∈ Icc 0 S) :
    ∃ (u : ℝ → Plane → Plane) (M : ℝ → ℝ),
      ContDiff ℝ ∞ (Function.uncurry u) ∧ (∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (u t)) ∧
      Continuous M ∧
      (∀ t, IsLeast {a : ℝ | 0 ≤ a ∧ ∀ x ∈ closure Ω, ‖gradientOperator (u t) x‖ ≤ a} (M t)) ∧
      ∀ x : Solenoidal Ω, ‖propagator h hs x‖ ≤ Real.exp (∫ t in s..S, M t) * ‖x‖ := by
  obtain ⟨u,hu,hvel⟩ := h.smooth
  obtain ⟨M,hM,hm⟩ := gradient_supremum dom hu
  refine ⟨u,M,hu,hvel,hM,hm,propagator_bound h hs hM (fun t => (hm t).1.1) ?_⟩
  exact fun t ht _ hZ =>
    mixed_energy (h.admissible t ht) hZ (smooth_slice hu t) (hvel t ht)
      fun x hx => (hm t).1.2 _ (subset_closure hx)

end SingleControl.Energy
