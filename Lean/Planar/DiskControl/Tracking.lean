module

public import Planar.DiskControl.Ramp
public import Planar.DiskControl.Coast

/-! # Uniform comparison during the free viscous interval -/

@[expose] public noncomputable section
namespace Planar.Interior.DiskControl
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
open WallEvolution (state)
variable {U V : Data Ω} {E : Submodule ℝ (X Ω)} {dom : Domain Ω Γ}
  {L : Solenoidal Ω →L[ℝ] ℝ} {ν d T b a c m M δ t : ℝ} {F : ℝ → H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Seed (Advance)

def error (T ν C : ℝ) (F : ℝ → H Ω) (b : ℝ) : ℝ :=
  Real.exp 1 * (4 * (T-b)^2 * C^2 + (1/ν) * Free.tailEnergy T F (T-b))

theorem duration (T : ℝ) : Tendsto (fun b => T-b) (𝓝[<] T) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := T)).sub
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio T) (a := T)))

theorem error_small (hT : 0 < T) (hf : MemLp F 2 τ) (ν C : ℝ) :
    Tendsto (error T ν C F) (𝓝[<] T) (𝓝 0) := by
  have h := duration T
  have ht := (Free.tailEnergy_small hT hf).comp h
  unfold error
  simpa [Function.comp_def] using ((((h.pow 2).const_mul 4).mul_const (C^2)).add
    (ht.const_mul (1/ν))).const_mul (Real.exp 1)

/-- Use four times the length as the scale in the local energy
comparison. The exponent is one, uniformly in the launch time. -/
theorem comparison (h : Pair dom E L U V) (hν : 0 < ν) (hb : 0 < b) (ht : b < T)
    (hf : MemLp F 2 τ) (hm : |m| ≤ M) (ha : |a| < δ) (ha' : mild ν a U)
    (hv : 4*(T-b)*(M+δ)*‖V.2.2.1‖ < 1/4)
    {z : X Ω} (hs : Advance ν F b T (state dom (ramp U V ν (T-b) a m)) z) :
    dist (curl Ω z) (ramp U V ν (T-b) a (m+a)).1 ^ 2 ≤
      error T ν (ν*(M+δ)*‖V.2.2.2‖) F b := by
  let d := T-b
  let C := ν*(M+δ)*‖V.2.2.2‖
  let Q := fun t => ramp U V ν d a (m+t*(a/d))
  let r := fun _ : ℝ => (ν * (a/(ν*d))) • V.1
  have hd : 0 < d := sub_pos.mpr ht
  have hc : Continuous Q := continuous_const.add
    ((continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const)
  have h₀ : Q 0 = ramp U V ν d a m := by simp [Q]
  have h₁ : Q d = ramp U V ν d a (m+a) := by simp only [Q,mul_div_cancel₀ _ hd.ne']
  have hA (t : ℝ) (hx : t ∈ Icc 0 d) :
      2 * ‖(4*d) • (Q t).2.2.1‖ + 1 ≤ 2 :=
    ramp_size hν hd ha' (along hd hx hm ha) hv
  have hB (t : ℝ) (hx : t ∈ Icc 0 d) :
      ‖(4*d) • (drift ν (Q t) - r t)‖ ≤ 4*d*C :=
    ramp_error h hν hd (along hd hx hm ha)
  have hn : d * (2/(4*d)) = 1/2 := by field_simp; norm_num
  obtain ⟨sol,hend⟩ := hs
  have hw := free_leg dom hν (by positivity : 0 < 4*d) hd
    (shift_force hb.le ht.le le_rfl hf) (by norm_num : (0:ℝ) ≤ 2) hn.le
    hc (continuous_const (y := (ν * (a/(ν*d))) • V.1)) (ramp_deriv hν hd U V a m)
    (fun _ _ => ramp_valid h _ _ _ _) hA hB sol hend
  have hi : (∫ t in (0:ℝ)..d, ‖F (b+t)‖^2) = Free.tailEnergy T F (T-b) := by
    rw [intervalIntegral.integral_comp_add_left (fun r => ‖F r‖^2) b,add_zero,
      Free.tailEnergy,ite_eq_right hd.not_ge,sub_sub_cancel]
    simp [d]
  have hc' : d*((4*d*C)^2/(4*d)) = 4*d^2*C^2 := by field_simp
  rw [h₀,h₁,state,curl_reconstruction,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add,
    hn,show (2:ℝ)*(1/2)=1 by norm_num,hc',hi] at hw
  exact hw

theorem tracking (h : Pair dom E L U V) (hν : 0 < ν) (hT : 0 < T)
    (hf : MemLp F 2 τ) (M δ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[<] T, ∀ m a : ℝ, |m| ≤ M → |a| < δ → mild ν a U →
    ∀ z : X Ω, Advance ν F b T (state dom (ramp U V ν (T-b) a m)) z →
      dist (energy Ω z) (energy Ω (state dom (ramp U V ν (T-b) a (m+a)))) < ε := by
  let B := (energy Ω).comp (reconstruction dom.curl_bijective).toContinuousLinearMap
  obtain ⟨η,hη,hb⟩ := Metric.uniformContinuous_iff.mp B.uniformContinuous ε hε
  have hc : Tendsto (fun b => 4*(T-b)*(M+δ)*‖V.2.2.1‖) (𝓝[<] T) (𝓝 0) := by
    simpa using (((duration T).const_mul 4).mul_const (M+δ)).mul_const ‖V.2.2.1‖
  have he := error_small hT hf ν (ν*(M+δ)*‖V.2.2.2‖)
  filter_upwards [(eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    he.eventually (gt_mem_nhds (sq_pos_of_pos hη))] with b hb' hbt h₁ h₂ m a hm ha ha' z hz
  have hs := comparison h hν hb' hbt hf hm ha ha' h₁ hz
  have hr := hb ((sq_lt_sq₀ dist_nonneg hη.le).mp (hs.trans_lt h₂))
  change dist (energy Ω (reconstruction dom.curl_bijective (curl Ω z))) _ < ε at hr
  rw [reconstruction_curl] at hr
  exact hr

variable {K : Type} [MetricSpace K]

def launch (dom : Domain Ω Γ) (U V : Data Ω) (ν d : ℝ) (A M : C(K,ℝ)) : C(K,X Ω) where
  toFun k := state dom (ramp U V ν d (A k) (M k))
  continuous_toFun := by
    apply (reconstruction dom.curl_bijective).continuous.comp
    exact (((A.continuous.div_const _).smul continuous_const).add
      (M.continuous.smul continuous_const)).fst

theorem launch_eq (h : Pair dom E L U V) (ν d : ℝ) (A M : C(K,ℝ)) (k : K) :
    L (energy Ω (launch dom U V ν d A M k)) = M k := ramp_level h _ _ _ _

end Planar.Interior.DiskControl
