module
public import SingleControl.EndpointRankLiftEquation

/-! # The analytic trajectory and the physical boundary solution -/

@[expose] public noncomputable section
namespace SingleControl.EndpointRank
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable [pa : GatePair] {Ω Γ : Set Plane} {a T ν : ℝ} {A B : Background Ω}
  {F : ℝ → H Ω} {x : H Ω} {v : X Ω} {d : Chart Ω Γ} {w : HarmonicLifts d}
  (l : TraceLifts w) (hA : A.j = l.velocity.first)
  (hB : B.j.val = l.velocity.second.val + (reconstruction w.mean.dom.curl_bijective l.scalar.value).val)
  (m : Action A) (n : Action B) (p : Products w.mean.dom)

omit pa in
theorem scaled_support (u : space a T true) :
    tsupport (Wall.scale u.val) ⊆ Icc a T := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact Ioo_subset_Icc_self (u.property.1 (subset_tsupport u.val (show u.val t ≠ 0 from
    fun hz => ht (by simp [Wall.scale,hz]))))

include hA hB m in
/-- The same velocity realizes the analytic residual and the physical equation. -/
theorem lifted_segment (hν : 0 < ν) (ht : 0 < T-a) (v : X Ω)
    (hf : MemLp (fun t => F (a+t)) 2 (volume.restrict (Icc (0:ℝ) (T-a))))
    (u : space a T true) :
    ∃ s : State Ω (T-a),
      Evolves p ht ν (curl Ω v) (wallDrift w.mean.dom ht n (weaken a T true u))
        (wallForce ht ν n (hf.toLp _) (weaken a T true u)) s ∧
      ∃ r : ScalarSegment l ν a T F v (fun _ => 0) (Wall.scale u.val),
        r.z T = s.1 ⟨T-a,right_mem_Icc.mpr ht.le⟩ := by
  let α := fun _ : ℝ => (0:ℝ)
  let β := fun _ : Unit => Wall.scale u.val
  have ha : ContDiff ℝ ∞ α := contDiff_const
  have hb : ContDiff ℝ ∞ (β ()) := contDiff_const.mul u.val.contDiff
  obtain ⟨k,he⟩ := m.feedback n w.mean.dom ν a (β := β) ha
    (hb.continuous.comp continuous_snd) ((hb.continuous_deriv (by simp)).comp continuous_snd)
  obtain ⟨y,_,hy⟩ := k.solve w.mean.dom hν ht v _ hf
  obtain ⟨e,q,hq⟩ := hy ()
  have hload (t : ℝ) (h : t ∈ Icc 0 (T-a)) :
      k.input ht (fun r => F (a+r)) () (y ()) t = F (a+t) +
        m.load n ν (α (a+t)) (β () (a+t)) (deriv α (a+t)) (deriv (β ()) (a+t))
          (w.mean.dom.tangent (q.z t)) := by
    rw [Feedback.input,Feedback.correction,Set.projIcc_of_mem _ h,← hq ⟨t,h⟩,he]
  refine ⟨path q,lifted_evolves p ht m n hf u q ?_,?_⟩
  · intro t h
    simpa only [α,deriv_const] using hload t h
  · have hs : ∃ r : ScalarSegment l ν a (a+(T-a)) F v α (β ()),
        r.z = fun t => q.z (t-a) := l.recover_segment hA hB m n ht ha hb
        (k.input_mem ht _ hf () (y ())) q hload
    rw [add_sub_cancel] at hs
    obtain ⟨r,hr⟩ := hs
    exact ⟨r,congrFun hr T⟩

include hA hB m in
theorem lifted_endpoint (hν : 0 < ν) (ha : 0 < a) (hat : a < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hv : Endpoint d ν a x F (fun _ => 0) (fun _ => 0) (val Ω v))
    (u : space a T true) :
    ∃ s : State Ω (T-a),
      Evolves p (sub_pos.mpr hat) ν (curl Ω v)
        (wallDrift w.mean.dom (sub_pos.mpr hat) n (weaken a T true u))
        (wallForce (sub_pos.mpr hat) ν n ((Planar.FreeControl.shift hf ha.le le_rfl).toLp _)
          (weaken a T true u)) s ∧
      Endpoint d ν T x F (fun _ => 0) (Wall.scale u.val)
        (val Ω (velocity w.mean.dom (sub_pos.mpr hat) s)) := by
  obtain ⟨s,h,r,hr⟩ := lifted_segment l hA hB m n p hν (sub_pos.mpr hat) v
    (Planar.FreeControl.shift hf ha.le le_rfl) u
  have h₀ : tsupport (fun _ : ℝ => (0:ℝ)) ⊆ Icc a T := by simp
  have hb : ContDiff ℝ ∞ (Wall.scale u.val) := contDiff_const.mul u.val.contDiff
  obtain ⟨z,hz⟩ := r.active continuous_const hb.continuous h₀ (scaled_support u)
  have he := z.join hv w.mean.dom.isOpen ha hat hf (fun _ _ => rfl)
    (zero_before hb.continuous (scaled_support u))
  rw [hz,hr] at he
  exact ⟨s,h,he⟩

end SingleControl.EndpointRank
