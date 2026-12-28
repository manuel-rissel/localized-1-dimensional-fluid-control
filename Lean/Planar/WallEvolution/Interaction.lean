module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.WallEvolution.Stationary

/-! # Stationary differentiation in the strong norm -/

@[expose] public noncomputable section
namespace Planar.Interior.WallEvolution
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

/-- Interpolate the initial vorticity and its formal tangent by a
smooth linear function of Euler time. -/
theorem tangent_approx (hw : W ∈ valid dom) (hd : D ∈ valid dom)
    (he : D.1 = linearized V W) (hS : 0 < S) :
    Approx dom (fixed V) 0 S (remove (fixed W) D 0) (S * (‖linearized V D‖ + 1)) := by
  intro r hr
  refine ⟨(valid dom).add_mem hw ((valid dom).smul_mem _ hd),?_⟩
  rw [remove_defect]
  change ‖(defect 0 V W 0 + D.1) + (r-0) • linearized V D‖ < _
  rw [defect_zero,sub_zero,he,neg_add_cancel,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hr.1]
  exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (lt_add_one _) hS)

theorem tangent_estimate (hw : W ∈ valid dom) (hd : D ∈ valid dom)
    (he : D.1 = linearized V W) (hS : 0 < S) (hS' : S ≤ 1)
    (h : Response dom (fixed V) 0 S (state dom W) z) :
    dist (curl Ω z) (W.1 - S • D.1) ≤ price 1 (2 * ‖V.2.2.1‖ + 2) *
      (S * (S * (‖linearized V D‖ + 1))) := by
  let a := 2 * ‖V.2.2.1‖ + 2
  have ha : 0 < a := by unfold a; positivity
  have hy : BoundedBy (fixed V) 0 1 a := fun _ _ =>
    add_lt_add_right (by norm_num : (1 : ℝ) < 2) _
  obtain ⟨Q,hq,hi,hz⟩ := seq_response h
  let P := remove (fixed W) D 0
  have h₀ : (P.q 0).1 = curl Ω (state dom W) := by
    change W.1 + (0-(0:ℝ)) • D.1 = _
    rw [sub_self,zero_smul,add_zero,curl_state]
  have h₁ : (P.q S).1 = W.1 - S • D.1 := by
    change W.1 + ((0:ℝ)-S) • D.1 = _
    rw [zero_sub,neg_smul,sub_eq_add_neg]
  let ε := S * (‖linearized V D‖ + 1)
  have hp := tangent_approx hw hd he hS
  have ht := (((hi.dist (tendsto_const_nhds (x := (P.q 0).1))).pow 2).add
    (((radius_limit.const_mul (S-0)).add_const ((S-0)*ε)).pow 2)).const_mul (price 1 a)
  have hh := le_of_tendsto_of_tendsto' ((hz.dist (tendsto_const_nhds (x := (P.q S).1))).pow 2)
    ht (fun n => small_leg (hq n) hp hy ha le_rfl hS hS')
  rw [h₀,h₁,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero,mul_zero,zero_add] at hh
  have hprice : 1 ≤ price 1 a := Real.one_le_exp_iff.mpr (by positivity)
  change _ ≤ price 1 a * (S * ε)
  have hε : 0 < ε := by unfold ε; positivity
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (zero_le_one.trans hprice) (by positivity))).mp
  rw [mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hprice (by decide)) (sq_nonneg _))

def Interacts (dom : Domain Ω Γ) (E : Submodule ℝ (X Ω)) : Prop :=
  ∀ V ∈ valid dom, state dom V ∈ E → convection dom V ∈ E →
    ∀ W ∈ valid dom, state dom W ∈ E → interaction dom V W ∈ E

/-- The steady interaction rule. The proof takes difference
quotients of the stationary responses in vorticity. -/
theorem interacts (hc : IsClosed (E : Set (X Ω))) (h : Returns.Stable (rule dom) E) :
    Interacts dom E := by
  intro V hv he hb W hw hw'
  obtain ⟨D,hd,hd'⟩ := valid_linearized hv hw
  let R := reconstruction dom.curl_bijective
  let A := R ⁻¹' (E : Set (X Ω))
  have hA : IsClosed A := hc.preimage R.continuous
  change linearized V W ∈ A
  rw [← hd',← hA.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let C := price 1 (2 * ‖V.2.2.1‖ + 2)
  let M := ‖linearized V D‖ + 1
  have he' : ∀ᶠ t : ℝ in 𝓝 0, C * (t * M) < ε :=
    ((continuous_const.mul (continuous_id.mul continuous_const) :
      Continuous (fun t : ℝ => C * (t*M))).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hε))
  obtain ⟨t,ht,ht',ht''⟩ := (eventually_mem_nhdsWithin.and
    ((he'.and (eventually_lt_nhds zero_lt_one)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have ht₀ : 0 < t := ht
  obtain ⟨z,hz⟩ := fixed_exists hv ht₀.le (state dom W)
  have hz' := fixed_preserves h hv he hb ht₀ _ (left_mem_Icc.mpr ht₀.le) _ hw' _ hz
  refine ⟨t⁻¹ • (W.1 - curl Ω z),?_,?_⟩
  · change R _ ∈ E
    rw [map_smul,map_sub,show R (curl Ω z) = z from reconstruction_curl _ _]
    exact E.smul_mem _ (E.sub_mem hw' hz')
  · have hi := tangent_estimate hw hd hd' ht₀ ht''.le hz
    rw [dist_eq_norm,show D.1 - t⁻¹ • (W.1 - curl Ω z) =
        t⁻¹ • (curl Ω z - (W.1 - t • D.1)) by
          rw [smul_sub,smul_sub,smul_sub,inv_smul_smul₀ ht₀.ne']; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht₀),← dist_eq_norm]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht₀).le)
    change t⁻¹ * (C * (t * (t*M))) < ε
    rwa [← mul_assoc C,← mul_assoc,show t⁻¹*(C*t) = C by
      rw [mul_left_comm,inv_mul_cancel₀ ht₀.ne',mul_one]]

theorem steady_interaction_rule (hc : IsClosed (E : Set (X Ω))) (h : Returns.Stable (rule dom) E)
    (hv : V ∈ valid dom) (he : state dom V ∈ E) (hb : convection dom V ∈ E) :
    (∀ S : ℝ, 0 < S → ∀ z : X Ω, z ∈ E ↔ ∃ v ∈ E, Response dom (fixed V) 0 S v z) ∧
    (∀ W ∈ valid dom, state dom W ∈ E → interaction dom V W ∈ E) :=
  ⟨fun _ hS => fixed_onto h hv he hb hS,interacts hc h V hv he hb⟩

end Planar.Interior.WallEvolution
