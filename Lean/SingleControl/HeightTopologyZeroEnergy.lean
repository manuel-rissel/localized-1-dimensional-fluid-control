module
public import SingleControl.HeightTopologyZeroLift

/-! # Vanishing vorticity for every pair of normal controls from rest -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Wall.Kinetic
open MeasureTheory Planar.InletProof
open scoped InnerProductSpace

namespace Flow
variable {q α β : ℝ → ℝ} {ν T : ℝ} (m : Flow p q ν T α β) {a b : ℝ} {P : ℝ → H Ω}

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

theorem vort_memLp : MemLp m.ω 2 (volume.restrict (Icc 0 T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine (m.energy.continuousLinearMap_comp ((curlJet Ω).comp (H1 Ω).subtypeL)).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (isCurl_iff _ _).mp (m.curl t (Ioo_subset_Ioc_self ht))

variable {m} {B : ℝ → H Ω} {K C : ℝ}

theorem Potential.fourth (h : m.Potential B) (l : VelocityInterpolation Ω K)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Fourth Ω (⇑(m.U t - B t)) (K*‖m.U t - B t‖*‖m.ω t‖) := by
  obtain ⟨v,hv,hc⟩ := h.jet ht
  rw [← hv,← hc]
  have hK := l.nonneg
  exact fourth_of_integral (by positivity) (Lp.aestronglyMeasurable _) (l.integrable v) (l.estimate v)

theorem Potential.power (h : m.Potential B) (dom : Domain Ω Γ) (hν : 0 < ν)
    (l : VelocityInterpolation Ω K) (hC : ScalarLady Ω C) (hp : m.Transport P) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      2 * ⟪turnField Ω (m.U s-B s),m.fluxField P s⟫_ℝ +
      ν/2 * ‖m.ω s‖^2 ≤ m.growth C K s * ‖m.U s-B s‖^2 := by
  filter_upwards [m.ambient,hp.product,ae_restrict_mem measurableSet_Ioo] with s hw hp' hs
  have hd : ⟪turnField Ω (m.U s-B s),m.grad s⟫_ℝ = ‖m.ω s‖^2 := by
    obtain ⟨v,hv,hc⟩ := h.jet (Ioo_subset_Ioc_self hs)
    rw [← hv]
    exact hw.power dom v hc
  rw [fluxField,inner_sub_right,real_inner_smul_right,hd]
  have hz : Product 0 (B s) 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω),
      Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hy
    rw [hx,hy,Pi.zero_apply,Pi.zero_apply,zero_smul]
  have he := h.fourth l (Ioo_subset_Ioc_self hs)
  have he' : Fourth Ω (⇑(m.U s-B s)) (K*‖m.U s-B s‖*‖m.ω s-0‖) := by
    rw [sub_zero]; exact he
  simpa only [sub_zero,growth] using
    transport_power hν hp' hz (m.velocity_four hC (Ioo_subset_Ioc_self hs)) he'

theorem Potential.vanish (h : m.Potential B) (dom : Domain Ω Γ) (hν : 0 < ν)
    (h₀ : m.U 0 = B 0) {t : ℝ} (ht : t ∈ Icc 0 T) : m.U t = B t := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨P,hp⟩ := m.transport dom
  have hz : ContinuousOn (fun s => m.U s - B s) (Icc 0 T) := m.continuous.sub h.continuous.continuousOn
  have h0 (s : ℝ) : 0 ≤ m.growth C K s := by unfold growth; positivity
  have hd : IntegrableOn (fun s => ν/2 * ‖m.ω s‖^2) (Icc 0 T) :=
    (m.vort_memLp.integrable_norm_pow (by norm_num)).const_mul _
  have he : ‖m.U t-B t‖^2 + (∫ s in (0:ℝ)..t, ν/2*‖m.ω s‖^2) ≤
      Real.exp (∫ s in (0:ℝ)..t, m.growth C K s) * ‖m.U 0-B 0‖^2 := by
    refine estimate (hz.norm.pow 2) hd (m.growth_integrable C K) (fun _ => by positivity) h0 ?_ t ht
    intro a ha b hb
    have hA := (m.flux_energy hp ha.1).mono_measure
      (Measure.restrict_mono_set _ (Icc_subset_Icc_right hb.2))
    exact integrate_power (Ω := Ω) (z := fun s => m.U s - B s) (A := m.fluxField P) ha.1 hb hz hA
      hd (m.growth_integrable C K) (h.balance dom hp ha.1 ha.2 hb) (h.power dom hν l hC hp)
  rw [h₀,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  have hi : 0 ≤ ∫ s in (0:ℝ)..t, ν/2 * ‖m.ω s‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
  have hq : ‖m.U t-B t‖^2 ≤ 0 := (le_add_of_nonneg_right hi).trans he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m.U t-B t)]))

end Flow
end SingleControl.HeightTopology
