module
public import SingleControl.EnergyStress

/-! # Continuity of the Euler propagator for the energy norm -/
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

variable {Y P : Motion Ω} {S s M ε : ℝ} {u : ℝ → Plane → Plane}

theorem Path.gradient_bound (h : Path dom Y S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ Z ∈ valid dom,
      |⟪curlVelocity dom Z.1,curlVelocity dom (linearized (Y.q t) Z)⟫_ℝ| ≤
        M * ‖curlVelocity dom Z.1‖^2 := by
  obtain ⟨u,hu,hvel⟩ := h.smooth
  let F := Function.uncurry u
  have hf : Continuous (fderiv ℝ F) := hu.continuous_fderiv (by simp)
  let B := ContinuousLinearMap.inr ℝ ℝ Plane
  have he (t : ℝ) (x : Plane) : fderiv ℝ (u t) x = (fderiv ℝ F (t,x)).comp B := by
    have hd := (hu.differentiable (by simp) (t,x)).hasFDerivAt
    exact (hd.comp x ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))).fderiv
  have hc : Continuous (fun p : ℝ × Plane => gradientOperator (u p.1) p.2) := by
    simp only [gradientOperator,he,Prod.mk.eta]
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod dom.bounded.isCompact_closure).exists_bound_of_continuousOn
    (s := Icc 0 S ×ˢ closure Ω) hc.continuousOn
  exact ⟨max M 0,le_max_right _ _,fun t ht _ hZ =>
    mixed_energy (h.admissible t ht) hZ (smooth_slice hu t) (hvel t ht)
      fun x hx => (hM (t,x) ⟨ht,subset_closure hx⟩).trans (le_max_left _ _)⟩

def Growth (dom : Domain Ω Γ) (Y : Motion Ω) (S M : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ Z ∈ valid dom,
    |⟪curlVelocity dom Z.1,curlVelocity dom (linearized (Y.q t) Z)⟫_ℝ| ≤
      M * ‖curlVelocity dom Z.1‖^2

theorem residual (hg : Growth dom Y S M) (hs : s ∈ Icc 0 S)
    (hp : Approx dom Y s S P ε) (t : ℝ) (ht : t ∈ Icc s S) :
    |2 * ⟪curlVelocity dom (P.q t).1,curlVelocity dom (P.r t)⟫_ℝ| ≤
      (2*M+1) * ‖curlVelocity dom (P.q t).1‖^2 + (‖curlVelocity dom‖*ε)^2 := by
  have h := hp t ht
  have he := hg t ⟨hs.1.trans ht.1,ht.2⟩ _ h.1
  let R := defect 0 (Y.q t) (P.q t) (P.r t)
  have hR : ‖curlVelocity dom R‖ ≤ ‖curlVelocity dom‖*ε :=
    ((curlVelocity dom).le_opNorm _).trans (mul_le_mul_of_nonneg_left h.2.le (norm_nonneg _))
  have hd : P.r t = -linearized (Y.q t) (P.q t) - R := by
    unfold R
    rw [defect,zero_smul,zero_sub]
    abel
  have h₁ := (abs_real_inner_le_norm (curlVelocity dom (P.q t).1)
    (curlVelocity dom R)).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))
  rw [hd,map_sub,map_neg,inner_sub_right,inner_neg_right,abs_le]
  rw [abs_le] at he h₁
  constructor <;> nlinarith only [he,h₁,sq_nonneg (‖curlVelocity dom (P.q t).1‖-‖curlVelocity dom‖*ε)]

theorem approximate_bound (hM : 0 ≤ M) (hg : Growth dom Y S M) (hs : s ∈ Icc 0 S)
    (hp : Approx dom Y s S P ε) :
    ‖curlVelocity dom (P.q S).1‖^2 ≤ Real.exp ((2*M+1)*(S-s)) *
      (‖curlVelocity dom (P.q s).1‖^2 + (‖curlVelocity dom‖*ε)^2) := by
  let a := 2*M+1
  let d := (‖curlVelocity dom‖*ε)^2
  let u := fun t => curlVelocity dom (P.q t).1
  let f (t : ℝ) := Real.exp (a * (S-t)) * (‖u t‖^2 + d)
  let g (t : ℝ) := Real.exp (a * (S-t)) *
    (2 * ⟪u t,curlVelocity dom (P.r t)⟫_ℝ - a * (‖u t‖^2 + d))
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hu : HasDerivAt u (curlVelocity dom (P.r t)) t :=
      (curlVelocity dom).hasFDerivAt.comp_hasDerivAt t (P.deriv t)
    have h := ((((hasDerivAt_id' t).const_sub S).const_mul a).exp).mul (hu.norm_sq.add_const d)
    convert h using 1
    dsimp [g]
    ring
  have hm : AntitoneOn f (Icc s S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc s S)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr ?_)
    apply le_trans (le_of_abs_le (residual hg hs hp t (interior_subset ht)))
    unfold a u d
    nlinarith [mul_nonneg hM (sq_nonneg (‖curlVelocity dom‖ * ε))]
  have h := hm (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  simp only [f,sub_self,mul_zero,Real.exp_zero,one_mul] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

theorem bound (h : Path dom Y S) (hs : s ∈ Icc 0 S)
    (hM : 0 ≤ M) (hg : Growth dom Y S M) (v : X Ω) :
    ‖energy Ω (evolution h.rich hs v)‖^2 ≤ Real.exp ((2*M+1)*(S-s)) * ‖energy Ω v‖^2 := by
  obtain ⟨P,hP,hi,he⟩ := seq_response (response h.rich hs v)
  have hi' := ((curlVelocity dom).continuous.tendsto _).comp hi
  have he' := ((curlVelocity dom).continuous.tendsto _).comp he
  have ht := ((hi'.norm.pow 2).add ((radius_limit.const_mul ‖curlVelocity dom‖).pow 2)).const_mul
    (Real.exp ((2*M+1)*(S-s)))
  have ha := le_of_tendsto_of_tendsto' (he'.norm.pow 2) ht
    (fun n => approximate_bound hM hg hs (hP n))
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,curlVelocity,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,reconstruction_curl] at ha
  exact ha
