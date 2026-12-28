module
public import SingleControl.ResetEvolutionFlux
public import Boundary.CurlDifference
public import Boundary.ForcedDifference
public import Boundary.ForceConstant

/-! # Stability of a free interval with a variable force and energy datum -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {K T : ℝ} {x y : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
local notation "J" => Ioo (T/2) T

def penalty (x y : H Ω) (F G : ℝ → H Ω) (T : ℝ) :=
  ‖x-y‖^2 + cost (F-G) 0 T

def reference (p : EnergyVelocity Ω ν T y G) (t : ℝ) :=
  scalarFour (curl Ω (p.w t)) ^ 2

theorem reference_mem (p : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hg : MemLp G 2 τ) :
    MemLp (reference p) 2 (volume.restrict J) := by
  obtain ⟨q⟩ := p.positive dom (dom.strong_evolution hν) hg
    (show T/2 ∈ Ioc 0 T from ⟨half_pos hT, (half_lt_self hT).le⟩)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous
  have hm := scalar_four_memLp (B := M^2)
    (q.continuous.aestronglyMeasurable measurableSet_Icc) q.dissipation q.gradient
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
  refine (hm.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)).ae_eq ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self q.agrees] with t ht
  rw [ht]
  rfl

theorem difference_bound (p : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν) (hT : 0 < T)
    (hg : MemLp G 2 τ) :
    ∃ C ≥ 0, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ u : EnergyVelocity Ω ν T x F,
      Free.Difference J C (penalty x y F G T) (u.w-p.w) (reference p) := by
  have hZ := reference_mem p dom hν hT hg
  let A (t : ℝ) := 1 + (4*K^2/ν)*‖p.w t‖^2
  let L := Real.exp (∫ r in (0:ℝ)..T, A r)
  let M := ∫ t in J, (reference p t)^2
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨max L M + ‖(reconstruction dom.curl_bijective).toContinuousLinearMap‖^2 * (L/ν),
    by positivity,?_⟩
  intro x F hf u
  have he : 0 ≤ penalty x y F G T := add_nonneg (sq_nonneg _) (cost_nonneg _ _ _)
  have hj : J ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (half_pos hT).le)
  refine u.general_difference p hT.le hν hj ?_ dom.curl_bijective hZ hM hL he le_rfl
  intro t ht
  have h := u.forced_stability p dom l hν hf hg t ht
  have hi : IntegrableOn A (Icc 0 T) :=
    (integrable_const 1).add ((p.energy.integrable_norm_pow (by norm_num)).const_mul _)
  have hA : Real.exp (∫ r in (0:ℝ)..t, A r) ≤ L := by
    rw [Real.exp_le_exp,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le hT.le]
    exact integral_mono_measure (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2))
      (Eventually.of_forall (fun _ => by unfold A; positivity)) (hi.mono_set Ioc_subset_Icc_self)
  rw [show penalty x y F G T = ‖x-y‖^2 + ∫ r in (0:ℝ)..T, ‖F r-G r‖^2 from
      congrArg (‖x-y‖^2 + ·) (cost_eq hT.le (F-G))] at he ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hA he)

theorem mixed_shift (u : EnergyVelocity Ω ν T x F) (p : EnergyVelocity Ω ν T y G)
    (hs : s ∈ J) {y' : H Ω} {F' : ℝ → H Ω} {p' : EnergyVelocity Ω ν (T-s) y' F'}
    (q : CurlPath p') (hw : p'.w = fun t => p.w (s+t))
    {C : ℝ} (hd : Free.Difference J C (penalty x y F G T) (u.w-p.w) (reference p)) :
    (∫ t in Ioo 0 (T-s), Free.mixed (fun r => u.w (s+r) - p.w (s+r))
      (fun r => (scalarFour (q.z r))^2) t) ≤ (C+C^2)*penalty x y F G T := by
  let m := Free.mixed (u.w-p.w) (reference p)
  refine le_trans ?_ hd.mixed_le
  calc
    _ = ∫ t in Ioo 0 (T-s), m (s+t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self q.agrees]
        with t ht
      rw [hw] at ht
      simp only [m,Free.mixed,Pi.sub_apply,ht,reference]
    _ = ∫ t in Ioo s T, m t := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (sub_nonneg.mpr hs.2.le),intervalIntegral.integral_comp_add_left,
        add_zero,add_sub_cancel,intervalIntegral.integral_of_le hs.2.le,
        integral_Ioc_eq_integral_Ioo]
    _ ≤ _ := by
      refine integral_mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo hs.1.le le_rfl))
        (ae_of_all _ fun t => ?_) hd.product_int
      change 0 ≤ m t
      unfold m Free.mixed reference
      positivity

theorem delayed_difference (u : EnergyVelocity Ω ν T x F) (p : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (l : VelocityInterpolation Ω K) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (hg : MemLp G 2 τ)
    {v w : X Ω} (hv : val Ω v = u.U T) (hw : val Ω w = p.U T)
    {C : ℝ} (hd : Free.Difference J C (penalty x y F G T) (u.w-p.w) (reference p)) :
    ∀ᵐ s ∂volume.restrict J, ‖curl Ω v - curl Ω w‖^2 ≤
      ‖curl Ω ((u.w-p.w) s)‖^2 +
      LocalizedBoundary.curlConstant Ω K ν * (1+C+C^2) * penalty x y F G T := by
  have hj : J ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (half_pos hT).le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hj u.agrees,
    ae_restrict_of_ae_restrict_of_subset hj p.agrees] with s hs ha hb
  have hs' : s ∈ Ico 0 T := ⟨(hj hs).1,hs.2⟩
  obtain ⟨u',hUa,hwa,⟨r⟩⟩ := u.after dom (dom.strong_evolution hν) hf hs' (u.w s) ha.symm
  obtain ⟨p',hUb,hwb,⟨q⟩⟩ := p.after dom (dom.strong_evolution hν) hg hs' (p.w s) hb.symm
  have h₀ : (0:ℝ) ∈ Icc 0 (T-s) := ⟨le_rfl,sub_nonneg.mpr hs.2.le⟩
  have h₁ : T-s ∈ Icc 0 (T-s) := ⟨h₀.2,le_rfl⟩
  have hr₀ := r.value 0 h₀ (u.w s) (ha.symm.trans u'.initial.symm)
  have hq₀ := q.value 0 h₀ (p.w s) (hb.symm.trans p'.initial.symm)
  have hr₁ := r.value (T-s) h₁ v (by simpa only [hUa,add_sub_cancel] using hv)
  have hq₁ := q.value (T-s) h₁ w (by simpa only [hUb,add_sub_cancel] using hw)
  have hp := r.difference q dom l hν
    (Planar.Interior.Passage.shift_force hs'.1 hs.2.le le_rfl hf)
    (Planar.Interior.Passage.shift_force hs'.1 hs.2.le le_rfl hg) 0 h₀
  have hc : (∫ t in Ioo 0 (T-s), ‖F (s+t) - G (s+t)‖^2) ≤ penalty x y F G T := by
    change cost (fun t => (F-G) (s+t)) 0 (T-s) ≤ _
    rw [cost_shift (F-G) s h₀.2,add_zero,add_sub_cancel]
    exact (cost_mono (Ioo_subset_Ioo_left hs'.1) (hf.sub hg)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  rw [Pi.sub_apply,map_sub,hr₁,hq₁,hr₀,hq₀]
  rw [hwa,hwb] at hp
  exact hp.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left (add_le_add hc (mixed_shift u p hs q hwb hd))
      (curlConstant_nonneg Ω K ν)).trans_eq (by ring)))

/-- Free evolution over a fixed positive interval has a continuous
strong endpoint under simultaneous perturbations of the energy datum
and the square-integrable force. The constant uses one reference solution. -/
theorem strong_endpoint (p : EnergyVelocity Ω ν T y G)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) (hg : MemLp G 2 τ) :
    ∃ C ≥ 0, ∀ {x : H Ω} {F : ℝ → H Ω}, MemLp F 2 τ →
      ∀ (u : EnergyVelocity Ω ν T x F) (v w : X Ω), val Ω v = u.U T → val Ω w = p.U T →
        ‖curl Ω v - curl Ω w‖^2 ≤ C * penalty x y F G T := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨C,hC,hc⟩ := difference_bound p dom l hν hT hg
  let L := LocalizedBoundary.curlConstant Ω K ν * (1+C+C^2)
  have hL : 0 ≤ L := mul_nonneg (curlConstant_nonneg Ω K ν) (by positivity)
  have ht := sub_pos.mpr (half_lt_self hT)
  refine ⟨(‖curl Ω‖^2 * C) / (T - T/2) + L,by positivity,?_⟩
  intro x F hf u v w hv hw
  have hd := hc hf u
  have h := delayed_difference u p dom l hν hT hf hg hv hw hd
  have he : ∀ᵐ s ∂volume.restrict J, ‖curl Ω v - curl Ω w‖^2 - L * penalty x y F G T ≤
      ‖curl Ω‖^2 * ‖(u.w-p.w) s‖^2 := by
    filter_upwards [h] with s hs
    exact (sub_le_iff_le_add.mpr hs).trans (Free.curl_sq_le _)
  have hi := integral_mono_ae (integrable_const _) (hd.d_int.const_mul _) he
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left ht.le,smul_eq_mul,integral_const_mul] at hi
  rw [add_mul,← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm, mul_assoc (‖curl Ω‖^2)]
  exact hi.trans (mul_le_mul_of_nonneg_left hd.d_energy (sq_nonneg _))

end SingleControl.Reset
