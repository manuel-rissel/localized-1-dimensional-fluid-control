module
public import SingleControl.TransportBridgeGlue
public import SingleControl.LastCutUnique
public import SingleControl.ClearanceZeroCut

/-! # Physical endpoints with zero prescribed inlet vorticity

The first gate carries the full normal control and has zero vorticity trace.
We use it after a free interval, then identify the strong trajectory with the
given variational one by uniqueness. The second gate is inactive throughout.
-/

@[expose] public noncomputable section
namespace SingleControl.TransportBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open SingleControl.Wall SingleControl.Reset
set_option maxHeartbeats 900000

variable {Ω Γ : Set Plane} {ν T s D : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {F : ℝ → H Ω}
  {d : Chart Ω (frontier Ω)} {x₀ : H Ω}

/-- Return to physical arclength coordinates with no scaling of the first gate. -/
private theorem first_ends (hd : c.Aligned d) {y : X Ω}
    (hr : @Endpoint p.gates Ω (frontier Ω) d ν T x₀ F α 0 (val Ω y)) :
    Ends p 0 ν T x₀ F α y := by
  let pa : GatePair := p.gates
  obtain ⟨r,hi,he⟩ := hr
  refine ⟨⟨r.U,r.u,r.ω,r.Dω,r.continuous,r.energy,r.value,r.curl,r.curl_continuous,
    r.curl_energy,r.momentum,?_,?_⟩,hi,he⟩
  · intro t ht ψ hψ hk
    refine (r.normal t ht ψ hψ hk).trans (Eq.trans ?_
      ((p.normal_integral hd (α t) 0 hψ.continuous).trans ?_))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z _
      simp only [Pi.zero_apply,zero_smul,add_zero]
    · simp [Planar.Wall.q₀]
  · filter_upwards [r.vorticity] with t ht
    intro i ψ hψ hk
    refine (ht i ψ hψ hk).trans ?_
    simp

variable {K : ℝ} {l : VelocityInterpolation Ω K} {v : V Ω T}
  {f : Drive Ω T} {U : ℝ → H Ω}

/-- Smooth normal control vanishing near the initial time can be recovered
from the zero-trace variational problem, including its full body force. -/
private theorem first_endpoint (h : Domain Ω Γ) (hY : ProfileLift p Y)
    (hν : 0 < ν) (hs : 0 < s) (hD : 0 < D) (he : s+D = T)
    (hα : ContDiff ℝ ∞ α) (hα' : tsupport α ⊆ Icc s T)
    (hf : ⇑f =ᵐ[time T] F)
    (b : Solution l ν x₀ (fun t => α t • Y) f 0 v U) :
    ∃ y : X Ω, val Ω y = U T ∧ Ends p 0 ν T x₀ F α y := by
  subst T
  let pa : GatePair := p.gates
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have h' := domain_whole_wall h
  obtain ⟨m⟩ := h'.harmonic_lifts h'.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := m.trace_lifts h' hd.oriented
  have hsT : s < s+D := lt_add_of_pos_right _ hD
  have h₀ : ∀ᵐ t ∂time s, α t • Y = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [zero_before hα.continuous hα' t ht.2,zero_smul]
  have hG := Lp.coeFn_zero (H1 Ω) 2 (time (s+D))
  have h₁ : ∀ᵐ t ∂time s, (0 : Lp (H1 Ω) 2 (time (s+D))) t = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hsT.le) hG
  let x := strongValue Ω (U s)
  have hx : val Ω x = U s := (b.smoothing h hν le_rfl hs.le hsT.le h₀ h₁).1 s ⟨hs,le_rfl⟩
  have hi : Endpoint d ν s x₀ F (fun _ => 0) (fun _ => 0) (val Ω x) :=
    hx.symm ▸ initial_endpoint b d h hν hs hsT.le h₀ h₁ hf
  have hF := (Lp.memLp f).ae_eq hf
  have hF' := hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs.le))
  obtain ⟨_,_,hz⟩ := hY.velocity h (α := fun t => α (s+t))
    (hα.continuous.comp (continuous_const.add continuous_id)) D
  obtain ⟨f',hf'⟩ := shift_Lp (D := D) hs.le le_rfl f
  have hg : ⇑(0 : Lp (H1 Ω) 2 (time D)) =ᵐ[time D]
      fun t => (0 : Lp (H1 Ω) 2 (time (s+D))) (s+t) := by
    filter_upwards [Lp.coeFn_zero (H1 Ω) 2 (time D),shift_ae hs.le le_rfl hG] with t ht ht'
    exact ht.trans ht'.symm
  obtain ⟨v',_,hv'⟩ := b.shift h.isOpen hs.le le_rfl hz .rfl hf' hg
  have hβ : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
  obtain ⟨_,_,ha⟩ := j.evolution hν hD x F (hF'.comp_measurePreserving (shift_preserves s D))
    α (fun _ : Unit => 0) hα (fun _ => hβ) continuous_const
    ((hβ.continuous_deriv (by simp)).comp continuous_snd)
  obtain ⟨a,ha',_⟩ := ha ()
  have he := (Cut.zero_unique h hY hd j hα.continuous a ha' hD hν rfl hF' l
    (hf'.trans (shift_ae hs.le le_rfl hf))).2 v' (fun t => U (s+t)) (hx.symm ▸ hv')
  refine ⟨reconstruction h.curl_bijective (a.z (s+D)),he.symm,first_ends hd ?_⟩
  have hzero : tsupport (0 : ℝ → ℝ) ⊆ Icc s (s+D) := by simp
  obtain ⟨r,hr⟩ := a.active hα.continuous continuous_zero hα' hzero
  have hend := r.join hi h.isOpen hs hsT hF (zero_before hα.continuous hα') (fun _ _ => rfl)
  exact hr ▸ hend

variable {x : Solenoidal Ω} {z : Scalar Ω}

/-- The zero vorticity profile still acts through the normal velocity. -/
theorem physical_zero (h : Acts dom c Y 0 0 T F α x z) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c 0) (hT : 0 < T)
    (hα : ContDiff ℝ ∞ α) (hcompact : HasCompactSupport α) (hs : tsupport α ⊆ Ioo 0 T)
    {f : Drive Ω T} (hf : ⇑f =ᵐ[time T] F) :
    Ends p 0 1 T x.val F α (reconstruction dom.curl_bijective z) := by
  obtain ⟨a,ha,ht,hsub⟩ : ∃ a, 0 < a ∧ a < T ∧ tsupport α ⊆ Icc a T := by
    rcases (tsupport α).eq_empty_or_nonempty with he | he
    · exact ⟨_,half_pos hT,half_lt_self hT,by simp [he]⟩
    obtain ⟨a,ha,hm⟩ := IsCompact.exists_isMinOn hcompact he continuous_id.continuousOn
    exact ⟨a,(hs ha).1,(hs ha).2,fun _ ht => ⟨hm ht,(hs ht).2.le⟩⟩
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨g,hg⟩ := joint_trace hφ hα.continuous T
  obtain ⟨B,hB,hb⟩ := hY.velocity dom hα.continuous T
  obtain ⟨v,U,hu⟩ := solve dom zero_lt_one hT l x.property hb hB f (wallSignal_trace dom g)
  have hi : U 0 = x.val := by
    obtain ⟨_,_,_,_,hw⟩ := hu.2
    exact Path.initial hw
  have hz := h U (run_of_solution dom hY hα.continuous hf hg (x := x) hu) hi
  rw [ClearanceBridge.zero_joint hg,map_zero] at hu
  obtain ⟨w,hw,he⟩ := first_endpoint dom hY zero_lt_one ha (sub_pos.mpr ht) (add_sub_cancel a T)
    hα hsub hf hu
  have h' : w = reconstruction dom.curl_bijective z := val_injective dom.isOpen (hw.trans hz)
  rwa [h'] at he

/-- The physical endpoint implication holds for every smooth inlet profile. -/
theorem physical_any (h : Acts dom c Y φ 0 T F α x z) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hT : 0 < T)
    (hα : ContDiff ℝ ∞ α) (hcompact : HasCompactSupport α) (hs : tsupport α ⊆ Ioo 0 T)
    {f : Drive Ω T} (hf : ⇑f =ᵐ[time T] F) :
    Ends p φ 1 T x.val F α (reconstruction dom.curl_bijective z) := by
  by_cases he : φ = 0
  · subst φ
    exact physical_zero h hY hφ hT hα hcompact hs hf
  exact physical h hY hφ (Function.ne_iff.mp he) hT hα hcompact hs hf

end SingleControl.TransportBridge
