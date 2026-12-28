module

public import Planar.InteriorProof.Steady

/-! # Recovering the constructed linearized group from small residuals -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {D : Set Plane} {dom : Domain Ω Γ}

/-- Differentiate a strongly continuous operator family on a differentiable
path. Only its action on the single fixed value needs a derivative. -/
theorem moving_deriv {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : ℝ → H →L[ℝ] H) (hA : Continuous (fun q : ℝ × H => A q.1 q.2))
    {f : ℝ → H} {t : ℝ} {a v : H}
    (hd : HasDerivAt (fun r => A r (f t)) a t) (hf : HasDerivAt f v t) :
    HasDerivAt (fun r => A r (f r)) (a + A t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd hf ⊢
  have htime : Tendsto (fun h : ℝ => t+h) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add
      (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds)
  have hv := (hA.tendsto (t,v)).comp (htime.prodMk_nhds hf)
  apply (hd.add hv).congr'
  filter_upwards with h
  change h⁻¹ • (A (t+h) (f t) - A t (f t)) + A (t+h) (h⁻¹ • (f (t+h)-f t)) =
    h⁻¹ • (A (t+h) (f (t+h)) - A t (f t))
  rw [map_smul,map_sub,← smul_add]
  congr 1
  abel

variable (u : tests dom D) (a : ℝ)

def backwardGroup (t : ℝ) := (group u).U ((-a)*t)

theorem backward_joint :
    Continuous (fun q : ℝ × Scalar Ω => backwardGroup u a q.1 q.2) :=
  (group u).joint.comp (((continuous_const (y := -a)).mul continuous_fst).prodMk continuous_snd)

theorem backward_deriv (Q : Data Ω) (hq : Q ∈ valid dom) (t : ℝ) :
    HasDerivAt (fun r => backwardGroup u a r Q.1)
      (backwardGroup u a t (linearized ((steady u a).q t) Q)) t := by
  have ht := ((hasDerivAt_id' t).sub_const t).const_mul (-a)
  rw [mul_one] at ht
  have hd := group_deriv u Q hq
  rw [show (0 : ℝ) = (-a)*(t-t) by ring] at hd
  have hc := (backwardGroup u a t).hasFDerivAt.comp_hasDerivAt t (hd.scomp t ht)
  have he (r) : backwardGroup u a t ((group u).U ((-a)*(r-t)) Q.1) =
      backwardGroup u a r Q.1 := by
    rw [backwardGroup,backwardGroup,← (group u).add]
    congr 2
    ring
  have hq' : linearized ((steady u a).q t) Q =
      (-a) • linearized (pack dom (Tests.scalarTest u)) Q := by
    simp only [steady,linearized,Prod.smul_fst,Prod.smul_snd,smul_apply,map_smul,smul_add]
  rw [hq']
  simp only [Function.comp_def, he] at hc
  exact hc

theorem response_deriv (W : Curve Ω Unit) (t : ℝ) (hw : W.q (t,()) ∈ valid dom) :
    HasDerivAt (fun r => backwardGroup u a r (W.q (r,())).1)
      (-backwardGroup u a t (linError 0 (steady u a) W (t,()))) t := by
  have h := moving_deriv _ (backward_joint u a)
    (backward_deriv u a _ hw t) (W.deriv t ())
  rw [linError,defect,zero_smul,zero_sub,map_sub,map_neg,neg_sub,sub_neg_eq_add,add_comm]
  exact h

theorem uniform_group {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Scalar Ω, ‖z‖ < δ → ∀ t ∈ Icc (0:ℝ) 1,
      ‖backwardGroup u a t z‖ < ε := by
  have h : ∀ᶠ z : Scalar Ω in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1,
      ‖backwardGroup u a t z‖ < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hc := ((backward_joint u a).comp
      (continuous_snd.prodMk continuous_fst)).norm
    exact (hc.continuousAt (x := ((0:Scalar Ω),t))).eventually
      (gt_mem_nhds (by change ‖backwardGroup u a t 0‖ < ε; rwa [map_zero,norm_zero]))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,hδ,fun z hz => hd (by rwa [dist_zero_right])⟩

theorem curl_linearized (v : X Ω) : curl Ω (Transport.linearized u a v) = (group u).U a (curl Ω v) :=
  curl_reconstruction dom.curl_bijective ((group u).U a (curl Ω v))

theorem steady_response (v : X Ω) :
    Response dom (steady u a) 0 1 v (Transport.linearized u a v) := by
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := uniform_group u a (half_pos hε)
  have hη := lt_min hδ hε
  let z := curl Ω (Transport.linearized u a v)
  obtain ⟨W,hw,he⟩ := (steady_rich u a).approximate zero_le_one 0
    (continuous_const (X := Unit) (y := z)) (half_pos hη) hη
  let Q := fun t => (W.q (t,())).1
  let V : Motion Ω :=
    ⟨fun t => W.q (t,()),fun t => W.r (t,()),
      W.cont.comp (continuous_id.prodMk continuous_const),
      W.slope.comp (continuous_id.prodMk continuous_const),fun t => W.deriv t ()⟩
  have hq : dist (Q 1) z < min δ ε := (he ()).trans_lt (half_lt_self (lt_min hδ hε))
  refine ⟨V,?_,?_,(lt_min_iff.mp hq).2.le⟩
  · intro t ht
    exact ⟨(hw t ht ()).1,(hw t ht ()).2.trans_le (min_le_right _ _)⟩
  have hh₁ := hg (Q 1-z) (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hq).1)
    1 ⟨zero_le_one,le_rfl⟩
  have hc : backwardGroup u a 1 z = curl Ω v := by
    unfold z backwardGroup
    rw [curl_linearized,mul_one,← (group u).add,neg_add_cancel,(group u).zero]
  rw [map_sub,hc,← dist_eq_norm] at hh₁
  let f (t : ℝ) := backwardGroup u a t (Q t)
  let r (t : ℝ) := -backwardGroup u a t (linError 0 (steady u a) W (t,()))
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (r t) (Icc 0 1) t :=
    (response_deriv u a W t (hw t ht ()).1).hasDerivWithinAt
  have hr (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖r t‖ ≤ ε/2 := by
    rw [show r t = -backwardGroup u a t (linError 0 (steady u a) W (t,())) from rfl,norm_neg]
    exact (hg _ ((hw t ht ()).2.trans_le (min_le_left _ _)) t ht).le
  have h₀ : f 0 = Q 0 := by unfold f backwardGroup; rw [mul_zero,(group u).zero]
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hr
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  rw [← dist_eq_norm,h₀,zero_sub,norm_neg,norm_one,mul_one] at hm
  exact (dist_triangle (Q 0) (f 1) _).trans ((add_le_add hm hh₁.le).trans_eq (add_halves _))

/-- Closure under each of the constant linearized groups of §6. No
additional regularity is required of the inserted velocity. -/
theorem steady_return {w : X Ω} (hu : u.val ∈ Seed.universal w)
    (hb : Tests.B u u ∈ Seed.universal w) (v : X Ω) (hv : v ∈ Seed.universal w) :
    Transport.linearized u a v ∈ Seed.universal w :=
  transport_return zero_lt_one (left_mem_Icc.mpr zero_le_one)
    (drive_valid u a) (drive_available u hb a)
    (steady_available u hu a 0) (steady_available u hu a 1)
    (steady_euler u a) (steady_rich u a) hv (steady_response u a v)

theorem constant_stable (dom : Domain Ω Γ) (w : X Ω) :
    Returns.Stable (Transport.constantRule dom) (Seed.universal w) := by
  rintro _ _ _ _ ⟨D,u,a,rfl,rfl,rfl,rfl⟩ hu _ hb v hv
  exact steady_return u a hu hb v hv

theorem constant_paths (dom : Domain Ω Γ) (D : Set Plane) :
    Tests.PhysicalPaths dom D (Transport.constantRule dom) :=
  Transport.paths dom D _ fun _ _ _ _ h => h

end Planar.Interior.Passage
