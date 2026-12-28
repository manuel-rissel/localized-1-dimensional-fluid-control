module

public import Boundary.Interpolation
public import Boundary.Comparison

/-!
# The energy estimate with a prescribed force

Write G for the weak gradient of the zero-trace scalar z, and J for the
positive quarter-turn. Testing the weak equation by z pairs the forcing
with -JG. Thus the only norm of the prescribed force in the estimate is
its space-time L² norm on the actual physical interval. No derivative or
boundary trace of the force appears.

This file starts from the tested identity. It derives the estimate for
the zero-initial-value part and the integrated fourth-power control of
the contribution with nonzero initial value.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open MeasureTheory Set Filter Spatial
open scoped Topology InnerProductSpace

variable {Ω : Set Plane} {ν b S T δ : ℝ} {F : ℝ → H Ω}

/-- Physical time at a given fast time. -/
def fastTime (b S δ s : ℝ) : ℝ := b - δ*S + δ*s

theorem fastTime_integrable {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (hδ : 0 < δ) (hi : IntervalIntegrable f volume (b-δ*S) b) :
    IntervalIntegrable (fun s => f (fastTime b S δ s)) volume 0 S := by
  have h := (hi.comp_add_left (b-δ*S)).comp_mul_left (c := δ)
  rw [sub_self, zero_div, sub_sub_cancel, mul_div_cancel_left₀ _ hδ.ne'] at h
  exact h

theorem fastTime_integral (b S δ : ℝ) (f : ℝ → ℝ) :
    δ * (∫ s in (0:ℝ)..S, f (fastTime b S δ s)) = ∫ t in b - δ*S..b, f t := by
  unfold fastTime
  rw [intervalIntegral.mul_integral_comp_mul_left (f := fun x => f (b - δ*S+x)),
    intervalIntegral.integral_comp_add_left, mul_zero, add_zero, sub_add_cancel]

theorem fastTime_memLp (hδ : 0 < δ) (hS : 0 ≤ S) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun s => F (fastTime b S δ s)) 2 (volume.restrict (Icc 0 S)) := by
  have hw := sub_le_self b (mul_nonneg hδ.le hS)
  have hf := hF.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)
  have hi : IntervalIntegrable F volume (b-δ*S) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hw).mpr (hf.integrable (by norm_num))
  have hj : IntervalIntegrable (fun t => ‖F t‖^2) volume (b-δ*S) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hw).mpr
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hm := ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp
    (fastTime_integrable hδ hi)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp (fastTime_integrable hδ hj))

theorem turnField_norm (G : H Ω) : ‖turnField Ω G‖ = ‖G‖ := by
  have he : ‖turnField Ω G‖ ^ 2 = ‖G‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [turnField_ae G] with x hx
    rw [hx, inner_turn]
    have hj : turn (turn (G x)) = -G x := by
      ext i
      fin_cases i <;> simp
    rw [hj, inner_neg_left, neg_neg]
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

/-- Weighted Young inequality for the distributional curl pairing. -/
theorem force_pair_bound (hν : 0 < ν) (f G : H Ω) :
    -2 * ⟪f,turnField Ω G⟫_ℝ ≤ ν * ‖G‖^2 + ν⁻¹ * ‖f‖^2 := by
  have h := (neg_le_abs _).trans (abs_real_inner_le_norm f (turnField Ω G))
  rw [turnField_norm] at h
  have hy : 2 * (‖f‖ * ‖G‖) ≤ ν * ‖G‖^2 + ν⁻¹ * ‖f‖^2 := by
    apply le_of_mul_le_mul_left _ hν
    rw [mul_add, ← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne']
    nlinarith [sq_nonneg (ν*‖G‖ - ‖f‖)]
  linarith

/-- The tested weak identity for a scalar carried by a divergence-free
drift with zero Dirichlet trace. The transport term cancels in this identity. -/
structure ScalarEnergy (ν b S δ : ℝ) (F : ℝ → H Ω) (z : ℝ → Scalar Ω)
    (G : ℝ → H Ω) : Prop where
  measurable : AEStronglyMeasurable z (volume.restrict (Icc 0 S))
  gradient : ∀ᵐ s ∂volume.restrict (Icc 0 S), DirichletGraph (z s) (G s)
  energy : MemLp G 2 (volume.restrict (Icc 0 S))
  balance : ∀ s ∈ Icc 0 S,
    ‖z s‖^2 + 2 * δ * ν * (∫ r in (0:ℝ)..s, ‖G r‖^2) =
      ‖z 0‖^2 - 2 * δ * (∫ r in (0:ℝ)..s,
        ⟪F (fastTime b S δ r), turnField Ω (G r)⟫_ℝ)

variable {z : ℝ → Scalar Ω} {G : ℝ → H Ω}

theorem ScalarEnergy.dissipation (h : ScalarEnergy ν b S δ F z G) (hS : 0 ≤ S) :
    IntervalIntegrable (fun s => ‖G s‖^2) volume 0 S :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
    ((memLp_two_iff_integrable_sq_norm h.energy.aestronglyMeasurable).mp h.energy)

theorem force_pair_integrable (hS : 0 ≤ S) (hF : MemLp F 2 (volume.restrict (Icc 0 S)))
    (hG : MemLp G 2 (volume.restrict (Icc 0 S))) :
    IntervalIntegrable (fun s => ⟪F s,turnField Ω (G s)⟫_ℝ) volume 0 S := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
  refine (hF.norm.integrable_mul hG.norm).mono'
    (hF.aestronglyMeasurable.inner
      ((turnField Ω).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)) ?_
  filter_upwards with s
  simpa only [Pi.mul_apply, Real.norm_eq_abs, turnField_norm] using
    abs_real_inner_le_norm (F s) (turnField Ω (G s))

/-- The energy estimate on every initial portion of the fast-time interval.
The right-hand side involves the entire physical interval and is independent
of the drift. -/
theorem ScalarEnergy.estimate (h : ScalarEnergy ν b S δ F z G) (hν : 0 < ν)
    (hδ : 0 < δ) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖z s‖^2 + δ*ν*(∫ r in (0:ℝ)..s, ‖G r‖^2) ≤
      ‖z 0‖^2 + ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) := by
  have hS := hs.1.trans hs.2
  let f (r : ℝ) := F (fastTime b S δ r)
  have hf : MemLp f 2 (volume.restrict (Icc 0 S)) := fastTime_memLp hδ hS ha hb hF
  have hsub : uIcc 0 s ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.1, uIcc_of_le hS]
    exact Icc_subset_Icc le_rfl hs.2
  have hi := (force_pair_integrable hS hf h.energy).mono_set hsub
  have hj := (h.dissipation hS).mono_set hsub
  have hk : IntervalIntegrable (fun r => ‖f r‖^2) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hl := hk.mono_set hsub
  have hp := intervalIntegral.integral_mono hs.1 (hi.const_mul (-2))
    ((hj.const_mul ν).add (hl.const_mul ν⁻¹)) (fun r => force_pair_bound hν (f r) (G r))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hj.const_mul ν) (hl.const_mul ν⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hp
  have hw := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖f r‖)) hk
  have he := h.balance s hs
  have ht : δ * (∫ r in (0:ℝ)..S, ‖f r‖^2) = ∫ t in b - δ*S..b, ‖F t‖^2 :=
    fastTime_integral b S δ (fun t => ‖F t‖^2)
  rw [← ht]
  change ‖z s‖^2 + 2 * δ * ν * (∫ r in (0:ℝ)..s, ‖G r‖^2) =
    ‖z 0‖^2 - 2 * δ * (∫ r in (0:ℝ)..s, ⟪f r,turnField Ω (G r)⟫_ℝ) at he
  linarith only [he, mul_le_mul_of_nonneg_left hp hδ.le,
    mul_le_mul_of_nonneg_left hw (mul_nonneg hδ.le (inv_nonneg.mpr hν.le))]

theorem ScalarEnergy.state (h : ScalarEnergy ν b S δ F z G) (hν : 0 < ν)
    (hδ : 0 < δ) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖z s‖^2 ≤ ‖z 0‖^2 + ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) := by
  have hn : 0 ≤ ∫ r in (0:ℝ)..s, ‖G r‖^2 :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => sq_nonneg _)
  exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hδ hν).le hn)).trans
    (h.estimate hν hδ ha hb hF hs)

theorem ScalarEnergy.force_only (h : ScalarEnergy ν b S δ F z G) (hz : z 0 = 0)
    (hν : 0 < ν) (hδ : 0 < δ) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖z s‖^2 ≤ ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) := by
  simpa only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
    h.state hν hδ ha hb hF hs

/-- Integrating the two-dimensional interpolation inequality costs only
one power of δ⁻¹. Both factors on the right come from the same balance. -/
theorem ScalarEnergy.fourth {a : ℝ → ℝ} {B L : ℝ} (h : ScalarEnergy ν b S δ F z G)
    (hν : 0 < ν) (hδ : 0 < δ) (hS : 0 ≤ S) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (he : ‖z 0‖^2 + ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) ≤ B)
    (hm : AEStronglyMeasurable a (volume.restrict (Icc 0 S)))
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 S), a s ^ 4 ≤ L * ‖z s‖^2 * ‖G s‖^2) :
    IntervalIntegrable a volume 0 S ∧
    IntervalIntegrable (fun s => a s ^ 4) volume 0 S ∧
    δ * (∫ s in (0:ℝ)..S, a s ^ 4) ≤ L*B*(ν⁻¹*B) := by
  have hd : δ * (∫ s in (0:ℝ)..S, ‖G s‖^2) ≤ ν⁻¹*B := by
    apply le_of_mul_le_mul_left _ hν
    rw [← mul_assoc ν ν⁻¹, mul_inv_cancel₀ hν.ne', one_mul, ← mul_assoc, mul_comm ν δ]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((h.estimate hν hδ ha hb hF (right_mem_Icc.mpr hS)).trans he)
  have hu : ∀ᵐ s ∂volume.restrict (Icc 0 S), a s ^ 4 ≤ L * B * ‖G s‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hl] with s hs hls
    exact hls.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((h.state hν hδ ha hb hF hs).trans he) hL) (sq_nonneg _))
  have hdiss := (h.dissipation hS).const_mul (L*B)
  have hi : Integrable (fun s => a s ^ 4) (volume.restrict (Icc 0 S)) := by
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp hdiss).mono' (hm.pow 4) ?_
    filter_upwards [hu] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a s ^ 4)] using hs
  have hi4 := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hi
  refine ⟨?_, hi4, ?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr
    refine ((integrable_const (1:ℝ)).add hi).mono' hm ?_
    filter_upwards with s
    simp only [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|a s|-1), sq_nonneg ((a s)^2-1), sq_abs (a s)]
  · have hint := intervalIntegral.integral_mono_ae_restrict hS hi4 hdiss hu
    rw [intervalIntegral.integral_const_mul] at hint
    refine (mul_le_mul_of_nonneg_left hint hδ.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg hL hB)

/-- Fourth-power control for the actual spatial L⁴ norm. -/
theorem ScalarEnergy.integrated {B : ℝ} (h : ScalarEnergy ν b S δ F z G)
    (hν : 0 < ν) (hδ : 0 < δ) (hS : 0 ≤ S) (ha : 0 ≤ b - δ*S) (hb : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) (hB : 0 ≤ B)
    (he : ‖z 0‖^2 + ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) ≤ B) :
    IntervalIntegrable (fun s => scalarFour (z s)) volume 0 S ∧
    IntervalIntegrable (fun s => scalarFour (z s) ^ 4) volume 0 S ∧
    δ * (∫ s in (0:ℝ)..S, scalarFour (z s) ^ 4) ≤ ladyConstant^2*B*(ν⁻¹*B) := by
  refine h.fourth hν hδ hS ha hb hF (sq_nonneg _) hB he
    (scalarFour_aestronglyMeasurable h.measurable) ?_
  filter_upwards [h.gradient] with s hs using hs.lady

/-- The velocity residual from the zero-trace scalar is O(δ^(3/4)). -/
theorem ScalarEnergy.residual {B : ℝ} (h : ScalarEnergy ν b S δ F z G)
    (hν : 0 < ν) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S)
    (ha : 0 ≤ b - δ*S) (hb : b ≤ T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hB : 0 ≤ B) (he : ‖z 0‖^2 + ν⁻¹*(∫ t in b - δ*S..b, ‖F t‖^2) ≤ B) :
    (∫ s in (0:ℝ)..S, δ * (1 + scalarFour (z s))) ≤
      fourthRoot δ ^ 3 * (2*S + ladyConstant^2*B*(ν⁻¹*B)) := by
  obtain ⟨hi,hj,hbound⟩ := h.integrated hν hδ hS ha hb hF hB he
  exact integrated_fourth_power hδ.le hδ1 hS hi hj hbound

/-- The transported scalar has bounded initial energy. The response
defining q starts at zero and is driven by the same physical force.
The bound on g is pointwise in time. -/
def EnergyData (Ω : Set Plane) (ν b S : ℝ) (F : ℝ → H Ω)
    (q : ℝ → ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ (C c M B : ℝ) (z : ℝ → ℝ → Scalar Ω), 0 ≤ C ∧ 0 < c ∧ 0 ≤ B ∧
    (∀ᶠ δ in 𝓝[>] 0, ∃ G, ScalarEnergy ν b S δ F (z δ) G ∧ ‖z δ 0‖^2 ≤ B) ∧
    (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume.restrict (Icc 0 S),
      g δ s ≤ C * (δ * (1 + scalarFour (z δ s))) + M * Real.exp (-c / Real.sqrt δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, ∃ v G, ScalarEnergy ν b S δ F v G ∧ v 0 = 0 ∧ q δ = ‖v S‖)

theorem EnergyData.estimates {q : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (h : EnergyData Ω ν b S F q g) (hν : 0 < ν) (hS : 0 ≤ S)
    (hb : 0 < b) (hbT : b ≤ T) (hF : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hg : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (g δ) volume 0 S ∧
       0 ≤ᵐ[volume.restrict (Icc 0 S)] g δ) :
    Tendsto (fun δ => accumulated (g δ) S) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ δ in 𝓝[>] 0, 0 ≤ q δ ∧
      (q δ)^2 ≤ ν⁻¹ * ∫ t in b - δ*S..b, ‖F t‖^2) := by
  obtain ⟨C,c,M,B,z,hC,hc,hB,hz,hu,hq⟩ := h
  have ht : Tendsto (fun δ : ℝ => b - δ*S) (𝓝[>] 0) (𝓝 b) := by
    have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, sub_zero] using (h0.mul_const S).const_sub b
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have ha := ht.eventually (lt_mem_nhds hb)
  constructor
  · have hf := (compressed_force_integral hS hb hbT hF).const_mul ν⁻¹
    rw [mul_zero] at hf
    refine residual_limit (a := fun δ s => scalarFour (z δ s))
      (B := ladyConstant^2*(B+1)*(ν⁻¹*(B+1))) hS hC hc hg ?_ hu
    filter_upwards [hp,ha,hz,hf.eventually (gt_mem_nhds zero_lt_one)]
      with δ hδ hstart hstate hforce
    obtain ⟨G,hid,hinit⟩ := hstate
    exact hid.integrated hν hδ hS hstart.le hbT hF (by positivity)
      (add_le_add hinit hforce.le)
  · filter_upwards [hp,ha,hq] with δ hδ hstart hresp
    obtain ⟨v,G,hid,hinit,hval⟩ := hresp
    rw [hval]
    exact ⟨norm_nonneg _,hid.force_only hinit hν hδ hstart.le hbT hF (right_mem_Icc.mpr hS)⟩

/-- A comparison on path tubes with the fourth-root collar. The two
energy estimates needed by the comparison follow from the weak balances. -/
def EnergyTubeBounds (Ω : Set (ℝ × ℝ)) (ν b S : ℝ) (F : ℝ → H Ω) (err : ℝ → ℝ) : Prop :=
  ∃ (C R c M : ℝ) (β q : ℝ → ℝ) (e g : ℝ → ℝ → ℝ),
    0 ≤ C ∧ 0 < R ∧ 0 < c ∧
    EnergyData Ω ν b S F q g ∧
    (∀ᶠ δ in 𝓝[>] 0, LayerEstimate S C R (fourthRoot δ) (e δ) (g δ)) ∧
    (∀ᶠ δ in 𝓝[>] 0, accumulated (e δ) S + fourthRoot δ < R →
      0 ≤ β δ ∧ β δ ≤ M * Real.exp (-c / Real.sqrt δ)) ∧
    ∀ η : ℝ, 0 < η → ∃ (A : ℝ) (w : ℝ → ℝ × ℝ → ℝ),
      (∀ᶠ δ in 𝓝[>] 0, AEStronglyMeasurable (w δ) (volume.restrict Ω)) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict Ω, |w δ x| ≤ A) ∧
      (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[>] 0) →
        ∀ᵐ x ∂volume.restrict Ω, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℝ, 0 < d ∧
          ∀ᶠ n in atTop, accumulated (e (u n)) S < d →
            |w (u n) x| ≤ ρ + A * Real.exp (-d / u n)) ∧
      ∀ᶠ δ in 𝓝[>] 0, err δ ≤ η + C * (q δ + δ⁻¹ * β δ) +
        C * Real.sqrt (∫ x in Ω, (w δ x)^2)

theorem EnergyTubeBounds.tube {err : ℝ → ℝ} (h : EnergyTubeBounds Ω ν b S F err)
    (hν : 0 < ν) (hS : 0 ≤ S) (hb : 0 < b) (hbT : b ≤ T)
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) : TubeBounds Ω ν b S F err := by
  obtain ⟨C, R, c, M, β, q, e, g, hC, hR, hc, henergy, he, ht, hdata⟩ := h
  have hg : ∀ᶠ δ in 𝓝[>] 0, IntervalIntegrable (g δ) volume 0 S ∧
      0 ≤ᵐ[volume.restrict (Icc 0 S)] g δ := by
    filter_upwards [he] with δ hδ
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hδ.int_g, hδ.g_nonneg⟩
  obtain ⟨hlim,hq⟩ := henergy.estimates hν hS hb hbT hF hg
  exact ⟨C, R, c, M, fourthRoot, β, q, e, g, hC, hR, hc, fourthRoot_small,
    hlim, he, ht, hq, hdata⟩

end LocalizedBoundary
