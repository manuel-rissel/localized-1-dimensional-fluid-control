module
public import SingleControl.MotionUniqueFlux
public import Boundary.Arc

/-!
# Power of the difference of two motions

Only the vorticity difference contributes to transport against the rotated
velocity difference. Spatial Hölder and interpolation leave an integrable
coefficient involving just the energy of the reference motion.
-/
@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}


private def cross (v u : Vec) : ℝ := ⟪turn v,u⟫_ℝ

private theorem cross_holder (v u : H Ω) :
    eLpNorm (fun x => cross (v x) (u x)) 2 (volume.restrict Ω) ≤
      eLpNorm (⇑v) 4 (volume.restrict Ω) * eLpNorm (⇑u) 4 (volume.restrict Ω) := by
  let := four_pair
  have hc : Continuous (Function.uncurry cross) :=
    (turn.continuous.comp continuous_fst).inner continuous_snd
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2)
    cross 1 hc (Lp.aestronglyMeasurable v) (Lp.aestronglyMeasurable u) (by
      filter_upwards with x
      simpa [cross,Arc.turn_norm] using abs_real_inner_le_norm (turn (v x)) (u x))
  simpa using h

private theorem lower_product {f : Plane → ℝ} {A B : ENNReal} {C D : ℝ}
    (he : eLpNorm f 2 (volume.restrict Ω) ≤ A*B)
    (hfin : A*B ≠ ⊤) (hc : A.toReal^2 ≤ C) (hd : B.toReal^2 ≤ D) :
    ∃ g : Scalar Ω, (⇑g =ᵐ[volume.restrict Ω] f) ∧ ‖g‖^2 ≤ C*D := by
  have h2 : MemLp f 2 (volume.restrict Ω) := he.trans_lt (lt_top_iff_ne_top.mpr hfin)
  refine ⟨h2.toLp f,h2.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin he) 2).trans ?_
  rw [ENNReal.toReal_mul,mul_pow]
  exact mul_le_mul hc hd (sq_nonneg _) ((sq_nonneg _).trans hc)

private theorem cross_bound {v u : H Ω} {C D : ℝ}
    (hv : Fourth Ω (⇑v) C) (hu : Fourth Ω (⇑u) D) :
    ∃ g : Scalar Ω, (∀ᵐ x ∂volume.restrict Ω, g x = cross (v x) (u x)) ∧
      ‖g‖^2 ≤ C * D := by
  exact lower_product (cross_holder v u)
    (ENNReal.mul_ne_top hv.mem.eLpNorm_ne_top hu.mem.eLpNorm_ne_top) hv.bound hu.bound

private theorem cross_difference (v u : Vec) (a b : ℝ) :
    ⟪turn (v-u),a • v - b • u⟫_ℝ = (a-b) * cross (v-u) v := by
  have hz : ⟪turn (v-u),v-u⟫_ℝ = 0 := by
    have h := inner_turn (v-u) (v-u)
    rw [real_inner_comm] at h
    linarith
  rw [inner_sub_right,sub_eq_zero] at hz
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,← hz,cross,sub_mul]

private theorem young {ν : ℝ} (hν : 0 < ν) (x y : ℝ) :
    2 * (x*y) ≤ ν*x^2 + ν⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ hν
  rw [mul_add,← mul_assoc ν ν⁻¹,mul_inv_cancel₀ hν.ne']
  nlinarith only [sq_nonneg (ν*x-y)]

private theorem absorb {ν : ℝ} (hν : 0 < ν) (w y K r D : ℝ)
    (hy : y^2 ≤ K*r*w*D) :
    2 * (w*y - ν*w^2) + ν/2*w^2 ≤ ν⁻¹/2 * (ν⁻¹*K*D)^2 * r^2 := by
  have h₁ := young hν w y
  have h₂ := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hν.le)
  have h₃ := young hν w (ν⁻¹*K*D*r)
  linarith only [h₁,h₂,h₃]

theorem transport_power {ν K D : ℝ} (hν : 0 < ν)
    {w z : Scalar Ω} {u v p q : H Ω} (hp : Product w u p) (hq : Product z v q)
    (hu : Fourth Ω (⇑u) D) (hv : Fourth Ω (⇑(u-v)) (K*‖u-v‖*‖w-z‖)) :
    2 * (⟪turnField Ω (u-v),p-q⟫_ℝ - ν*‖w-z‖^2) + ν/2*‖w-z‖^2 ≤
      ν⁻¹/2 * (ν⁻¹*K*D)^2 * ‖u-v‖^2 := by
  obtain ⟨g,hg,hb⟩ := cross_bound hv hu
  have he : ⟪turnField Ω (u-v),p-q⟫_ℝ = ⟪w-z,g⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp,hq,hg,turnField_ae (u-v),Lp.coeFn_sub p q,Lp.coeFn_sub w z,
      Lp.coeFn_sub u v] with x hp' hq' hg' ht ha hb' hc
    simp only [ht,hg',ha,hb',hc,Pi.sub_apply,hp',hq',Real.inner_apply,cross_difference]
  rw [he]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (w-z) g)
  linarith only [h,absorb hν _ _ _ _ _ hb]

end SingleControl.Wall.Kinetic

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)

open Kinetic
variable {P Q : ℝ → H Ω} {K C : ℝ}

/-- The growth rate involves the H¹ energy of just one of the trajectories. -/
def growth (C K : ℝ) (s : ℝ) : ℝ :=
  ν⁻¹/2 * (ν⁻¹*K*(4*C * ‖m.U s‖ * ‖m.u s‖))^2

theorem growth_integrable (C K : ℝ) : IntegrableOn (m.growth C K) (Icc 0 T) := by
  have h := m.energy
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  have hi : IntegrableOn (fun s => ‖m.u s‖^2) (Icc 0 T) := h.integrable_norm_pow (by norm_num)
  have hc : ContinuousOn (fun s => ν⁻¹/2 * (ν⁻¹*K*(4*C * ‖m.U s‖))^2) (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.mul m.continuous.norm)).pow 2)
  refine (hi.mul_continuousOn hc isCompact_Icc).congr ?_
  filter_upwards with s
  unfold growth
  ring

theorem vort_memLp : MemLp m.vort 2 (volume.restrict (Icc 0 T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine (m.energy.continuousLinearMap_comp ((curlJet Ω).comp (H1 Ω).subtypeL)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (isCurl_iff _ _).mp (m.curl t (Ioo_subset_Ioc_self ht))

theorem difference_four (l : VelocityInterpolation Ω K) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Fourth Ω (⇑(m.U t - n.U t)) (K*‖m.U t - n.U t‖*‖m.vort t - n.vort t‖) := by
  obtain ⟨v,hv,hc⟩ := m.difference_jet n ht
  rw [← hv,← hc]
  have hK := l.nonneg
  exact fourth_of_integral (by positivity) (Lp.aestronglyMeasurable _) (l.integrable v) (l.estimate v)

theorem kinetic_power (dom : Domain Ω Γ) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (hC : ScalarLady Ω C)
    (hp : m.Transport P) (hq : n.Transport Q) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      2 * ⟪turnField Ω (m.U s - n.U s),m.totalFlux P s - n.totalFlux Q s⟫_ℝ +
        ν/2 * ‖m.vort s - n.vort s‖^2 ≤ m.growth C K s * ‖m.U s - n.U s‖^2 := by
  filter_upwards [m.diffusion_power n dom,hp.product,hq.product,
    ae_restrict_mem measurableSet_Ioo] with s hd hp' hq' hs
  rw [totalFlux,totalFlux,add_sub_add_right_eq_sub,sub_sub_sub_comm,
    ← smul_sub,inner_sub_right,real_inner_smul_right,hd]
  exact transport_power hν hp' hq' (m.velocity_four hC (Ioo_subset_Ioc_self hs))
    (m.difference_four n l (Ioo_subset_Ioc_self hs))

end SingleControl.Wall.Motion
