module
public import SingleControl.EnergyForce

/-!
# A common return schedule for time-dependent forcing

Whenever a constant impulse direction meets the strict error bound at one
instant, it still works for nearby instants uniformly in the corrector
parameter. A Lebesgue number supplies one partition for the compact family.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage WallEvolution Seed
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ}
  {K : Type} [MetricSpace K] [CompactSpace K] {ν h a b s t S T c : ℝ}
  {F : ℝ → H Ω} {E : Submodule ℝ (X Ω)} {D : Data Ω}
  {Y : Motion Ω} {Z Z' : Curve Ω K}

theorem schedule (p : Curve Ω K)
    (hν : 0 < ν) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hv : ∀ u ∈ Icc b T, ∀ k, p.q (u,k) ∈ valid dom)
    (hA : ∀ u ∈ Icc b T, ∀ k, 2 * ‖h • (p.q (u,k)).2.2.1‖ + 1 < a)
    (hB : ∀ u ∈ Icc b T, ∃ D ∈ valid dom, state dom D ∈ E ∧
      ∀ k, ‖h • (drift ν (p.q (u,k)) - (p.r (u,k) - D.1))‖ < c) :
    Schedule ν F E b (p.state dom b) T (p.state dom T) (exponent a h b T) (cost ν h c F b T) := by
  let I := {D // D ∈ valid dom ∧ state dom D ∈ E}
  let G := fun D : I => interior {u : ℝ | ∀ k,
    ‖h • (drift ν (p.q (u,k)) - (p.r (u,k) - D.val.1))‖ < c}
  have hcover : Icc b T ⊆ ⋃ i, G i := by
    intro u hu
    obtain ⟨D,hd,hj,hc⟩ := hB u hu
    refine mem_iUnion.mpr ⟨⟨D,hd,hj⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    have he : ∀ᶠ d : ℝ in 𝓝 0, ∀ k ∈ (univ : Set K),
        ‖h • (drift ν (p.q (u+d,k)) - (p.r (u+d,k) - D.1))‖ < c := by
      apply uniform_lt isCompact_univ
        (f := fun d k => ‖h • (drift ν (p.q (u+d,k)) - (p.r (u+d,k) - D.1))‖)
      · have ht : Continuous (fun x : ℝ × K => (u+x.1,x.2)) :=
          (continuous_const.add continuous_fst).prodMk continuous_snd
        exact ((continuous_const (y := h)).smul (((drift_continuous ν).comp (p.cont.comp ht)).sub
          ((p.slope.comp ht).sub (continuous_const (y := D.1))))).norm
      · simpa only [add_zero] using (fun k (_ : k ∈ (univ : Set K)) => hc k)
    have ht : Tendsto (fun t => t-u) (𝓝 u) (𝓝 (0:ℝ)) := by
      simpa using (show Continuous (fun t => t-u) by fun_prop).tendsto u
    refine (ht.eventually he).mono ?_
    intro v hv k
    simpa using hv k (mem_univ k)
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => isOpen_interior) hcover
  refine subdivide (fun s t => Schedule ν F E s (p.state dom s) t (p.state dom t)
    (exponent a h s t) (cost ν h c F s t)) hbT ?_ ?_ hδ ?_
  · intro t _
    simpa [exponent,cost] using Schedule.start (ν := ν) (F := F) (E := E) t (p.state dom t)
  · intro s hs r hr t ht ps pt
    simpa only [exponent_add,cost_add (hb.trans hs.1) hr.1 ht.1 ht.2 hf] using Passage.append ps pt
  · intro s hs t ht hst
    obtain ⟨i,hi⟩ := hd _ hs
    refine p.schedule i.property.1 i.property.2 hν hh ha (hb.trans hs.1) ht.1.le
      (hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2)))
      (fun u hu => hv u (Icc_subset_Icc hs.1 ht.2 hu))
      (fun u hu => hA u (Icc_subset_Icc hs.1 ht.2 hu)) ?_
    intro u hu
    have hu' : u ∈ Metric.ball s δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2]
    exact interior_subset (hi hu')

/-- Apply the time-dependent schedule on one scaled leg. -/
theorem leg
    (hν : 0 < ν) (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hst : s ≤ t) (hT : T-b = (t-s)*h)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hy : Along dom E Y s t) (hz : Accuracy dom ν Y Z s t c)
    (hr : Ready ν h a c Y Z s t) :
    Schedule ν F E b (slice dom Y Z h s) T (slice dom Y Z h t)
      (exponent a h b T) (cost ν h c F b T) := by
  have ht : b ≤ T := sub_nonneg.mp (hT.symm ▸ mul_nonneg (sub_nonneg.mpr hst) hh.le)
  have he (u) (hu : u ∈ Icc b T) : clock h b s u ∈ Icc s t := by
    unfold clock
    exact ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hu.1) hh.le),
      (le_sub_iff_add_le'.mp ((div_le_iff₀ hh).mpr (by rw [← hT]; linarith [hu.2])))⟩
  have hi (u v) (hvu : clock h b s u = v) :
      (run Y Z h b s).state dom u = slice dom Y Z h v := by
    subst v
    rfl
  rw [← hi b s (by simp [clock]), ← hi T t (by
    unfold clock; rw [hT,mul_div_cancel_right₀ _ hh.ne',add_sub_cancel])]
  apply schedule (run Y Z h b s) hν hh ha hb ht hf
  · intro u hu k
    exact (valid dom).add_mem ((valid dom).smul_mem _ (hy _ (he u hu)).1) (hz _ (he u hu) k).1
  · intro u hu k
    change 2 * ‖h • (h⁻¹ • Y.q (clock h b s u) + Z.q (clock h b s u,k)).2.2.1‖ + 1 < a
    rw [run_operator hh]
    exact (hr _ (he u hu) k).1
  · intro u hu
    obtain ⟨D,hD,hjump,hder⟩ := (hy _ (he u hu)).2
    refine ⟨(h⁻¹*h⁻¹) • D,(valid dom).smul_mem _ hD,?_,?_⟩
    · rw [state,Prod.smul_fst,map_smul]
      exact E.smul_mem _ hjump
    intro k
    change ‖h • (drift ν (h⁻¹ • Y.q (clock h b s u) + Z.q (clock h b s u,k)) -
      (h⁻¹ • (h⁻¹ • Y.r (clock h b s u) + Z.r (clock h b s u,k)) -
        (h⁻¹ * h⁻¹) • D.1))‖ < c
    unfold selfAdvection at hder
    rw [hder, run_residual ν hh]
    exact (hr _ (he u hu) k).2

/-- Backward and forward Euler legs with a common insertion time. -/
theorem scheduled_pair
    (hstart : Available dom E Y 0) (hend : Available dom E Y S)
    (hν : 0 < ν) (ha : 0 < a) (hs : s ∈ Icc 0 S)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hy : Along dom E Y 0 S) (hbound : BoundedBy Y 0 S a)
    (hz : Accuracy dom ν Y Z 0 S c) (hz' : Accuracy dom ν Y Z' s S c) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < h → ∀ b : ℝ, 0 < b → T-b = 2*S*h →
      ∃ r : ℝ, Schedule ν F E b (Z.state dom S) r (slice dom Y Z h s)
        (exponent a h b r) (cost ν h c F b r) ∧
        Schedule ν F E r (slice dom Y Z' h s) T (Z'.state dom S)
        (exponent a h r T) (cost ν h c F r T) := by
  filter_upwards [ready hbound.backward hz.backward,
    ready (hbound.mono le_rfl hs.2) (hz.mono le_rfl hs.2),
    ready (hbound.mono hs.1 le_rfl) hz'] with h hr hu hv hh b hb hT
  let m := b + S*h
  let r := m + s*h
  have hS := hs.1.trans hs.2
  have hm : b ≤ m := le_add_of_nonneg_right (mul_nonneg hS hh.le)
  have hmr : m ≤ r := le_add_of_nonneg_right (mul_nonneg hs.1 hh.le)
  have hrT : T-r = (S-s)*h := by unfold r m; linarith
  have hrt : r ≤ T := sub_nonneg.mp (by rw [hrT]; exact mul_nonneg (sub_nonneg.mpr hs.2) hh.le)
  have hf' (t : ℝ) (ht : t ≤ T) : MemLp F 2 (volume.restrict (Icc 0 t)) :=
    hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht))
  have p := leg hν hh ha.le hb.le hS (T := m)
    (by unfold m; ring) (hf' _ (hmr.trans hrt)) hy.backward hz.backward hr
  have q := leg hν hh ha.le (hb.le.trans hm) hs.1 (T := r)
    (by unfold r; ring) (hf' _ hrt) (hy.mono le_rfl hs.2) (hz.mono le_rfl hs.2) hu
  have e := leg hν hh ha.le ((hb.le.trans hm).trans hmr) hs.2 hrT hf
    (hy.mono hs.1 le_rfl) hz' hv
  refine ⟨r,?_,?_⟩
  · have j := Passage.append (Passage.append (Passage.append (rev_start hend b h Z) p)
      (rev_middle hstart m S h Z)) q
    simpa only [zero_add,add_zero,exponent_add,cost_add hb.le hm hmr hrt hf] using j
  · simpa only [add_zero] using Passage.append e (forward_end hend T h Z')

variable {v z : X Ω}

/-- The return estimate allows a force taking its values anywhere in E. -/
theorem return_comparison {E : Submodule ℝ (X Ω)} (hS : 0 < S) (hs : s ∈ Icc 0 S)
    (hstart : Available dom E Y 0) (hend : Available dom E Y S)
    (hy : Along dom E Y 0 S) (hv : v ∈ E)
    (approx : ApproxPair dom Y s S v z) : ProgramComparison E z := by
  intro ν T hν hT F hf K _ _ A
  obtain ⟨a,ha,ha'⟩ := exists_bound Y 0 S
  let C := Real.exp (2*S*a)
  have hC : 0 < C := Real.exp_pos _
  have hp := amp_pos dom
  refine ⟨amp dom*C^2*(‖curl Ω‖+1),by positivity,?_⟩
  intro L hL ε hε
  let δ := ε / (amp dom * (2*C^2+2*C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : amp dom * (2*C^2+2*C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨c,hc,hcost⟩ := total_cost ν hS hT hf hδ
  obtain ⟨Z,Z',hz,hz',hl,hm,hn⟩ := approx ν hν K A L hL δ c hδ hc
  have hsch := scheduled_pair hstart hend hν ha hs hf hy ha' hz hz'
  filter_upwards [hcost,(scale_limit T S).eventually hsch,
    (eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with b hb' hready hb hbt V
  have hbk : b < T := hbt
  let h := scale T S b
  obtain ⟨r,p,q⟩ := hready (scale_pos hS hbk) b hb (scale_id hS T b)
  have htotal : cost ν h c F b r + cost ν h c F r T ≤ δ^2 := by
    rw [cost_add hb.le p.bounds.1 q.bounds.1 le_rfl hf]
    exact hb'
  have hmatch (k : K) : dist
      (curl Ω ((slice dom Y Z h s + A • ContinuousMap.const K v) k))
      (curl Ω (slice dom Y Z' h s k)) ≤ δ := by
    rw [curl_jump,curl_slice,curl_slice,add_assoc,dist_add_left]
    exact hm k
  obtain ⟨W,hw,he⟩ := split_track dom hν hb hf (p.jump hv A) q hC hδ
    (total_exponent a hS hbk r) htotal L (L + A • ContinuousMap.const K z)
    (fun k => by rw [Curve.curl_state]; exact hl k) hmatch
    (fun k => by rw [curl_jump,Curve.curl_state]; exact hn k) V
  refine ⟨W,hw,?_⟩
  simpa only [hd] using recover dom hC hδ _ _ _ _ he

end SingleControl.Energy
