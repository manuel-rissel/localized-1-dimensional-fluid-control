module
public import SingleControl.MotionUnique
public import SingleControl.ConeScalarInput

/-!
# Retaining interior times when gluing canonical wall solutions

The endpoint constructions of Boundary.ActiveGluing and
Boundary.ScalarSegment are adapted here to keep the velocity
representative throughout the whole time interval.
-/

@[expose] public noncomputable section
variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.Free
open Set Filter MeasureTheory Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {ν b T : ℝ}
  {F : ℝ → H Ω} {α β : ℝ → ℝ} {z : X Ω}

namespace ActiveSegment
variable (r : ActiveSegment c ν b T F z α β)

private theorem path_joined_momentum {s : Solution c ν b F (fun _ => 0) (fun _ => 0)}
    (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hU : s.U b = r.U b) :
    Momentum ν T (splice b s.U r.U) (splice b s.u r.u) F := by
  intro φ hφ hk hs hd χ hχ hk' hs'
  have hr := r.initialFormula hbT hF φ hφ hk hs hd χ hχ hk' hs'
  rw [← hU] at hr
  apply Tested.join (Ω := Ω) (h φ hφ hk hs hd χ hχ hk' hs') hr hb hbT.le
  · intro t ht
    simp only [splice_left ht.2.le]
  · intro t ht
    simp only [splice_right ht.1]

private theorem path_joined_vorticity (s : Solution c ν b F (fun _ => 0) (fun _ => 0))
    (hb : 0 ≤ b) (hbT : b ≤ T) (hβ : ∀ t ≤ b, β t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), VorticityTrace c (β t)
      (splice b s.ω r.ω t) (fun i => splice b (s.Dω i) (r.Dω i) t) := by
  rw [split_measure hb hbT, ae_add_measure_iff]
  constructor
  · filter_upwards [s.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa only [splice_left hm.2.le,hβ t hm.2.le] using ht
  · filter_upwards [r.vorticity,ae_restrict_mem measurableSet_Ioo] with t ht hm
    simpa only [splice_right hm.1] using ht

private def path_joined (s : Solution c ν b F (fun _ => 0) (fun _ => 0))
    (h : TerminalFormula T s) (hb : 0 ≤ b) (hbT : b < T)
    (hF : MemLp F 2 (volume.restrict (Icc b T)))
    (hα : ∀ t ≤ b, α t = 0) (hβ : ∀ t ≤ b, β t = 0)
    (hU : s.U b = r.U b) (hω : s.ω b = r.ω b) :
    Solution c ν T F α β where
  U := splice b s.U r.U
  u := splice b s.u r.u
  ω := splice b s.ω r.ω
  Dω i := splice b (s.Dω i) (r.Dω i)
  continuous := splice_continuous (s.continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hU
  energy := splice_memLp hbT.le s.energy r.energy
  value := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.value t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.value t ⟨he,ht.2⟩
  curl := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he] using s.curl t ⟨ht.1,he⟩
    · simpa only [splice_right he] using r.curl t ⟨he,ht.2⟩
  curl_continuous := splice_continuous (s.curl_continuous.mono (fun _ ht => ⟨ht.1.1,ht.2⟩))
    (r.curl_continuous.mono (fun _ ht => ⟨ht.2,ht.1.2⟩)) hω
  curl_energy a ha i := splice_memLp hbT.le (s.curl_energy a ha i) (r.curl_energy i)
  momentum := r.path_joined_momentum h hb hbT hF hU
  normal := by
    intro t ht
    rcases le_or_gt t b with he|he
    · simpa only [splice_left he,hα t he,hβ t he] using s.normal t ⟨ht.1,he⟩
    · rw [splice_right he]
      exact r.normal t ⟨he.le,ht.2⟩
  vorticity := r.path_joined_vorticity s hb hbT.le hβ

theorem path_join (s : Solution c ν b F (fun _ => 0) (fun _ => 0))
    (hend : s.U b = val Ω z)
    (hΩ : IsOpen Ω) (hb : 0 < b) (hbT : b < T)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T)))
    (hα : ∀ t ≤ b, α t = 0) (hβ : ∀ t ≤ b, β t = 0) :
    ∃ p : Solution c ν T F α β, p.U = splice b s.U r.U := by
  have hv := (s.value b ⟨hb,le_rfl⟩).trans hend
  have hn : (s.u b).val 0 ∈ Solenoidal Ω := hv.symm ▸ val_mem Ω z
  let w : X Ω := ⟨(s.u b).val,(s.u b).property,hn⟩
  have hw : w = z := val_injective hΩ hv
  have hω : Spatial.curl Ω w = s.ω b :=
    (curl_agrees w _).mp (s.curl b ⟨hb,le_rfl⟩)
  rw [hw] at hω
  have hl := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hbT.le))
  have hr := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hb.le))
  exact ⟨r.path_joined s (terminalFormula hb hl) hb.le hbT hr hα hβ
    (hend.trans r.initial.symm) (hω.symm.trans r.initial_curl.symm),rfl⟩

end ActiveSegment
end LocalizedBoundary.Free

namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w : HarmonicLifts c}

namespace ScalarSegment

variable {l : TraceLifts w} {ν b T : ℝ} {F : ℝ → H Ω} {x : X Ω} {α β : ℝ → ℝ}

omit spatialPair in
private theorem path_square_integrable {V : Type*} [NormedAddCommGroup V] {f : ℝ → V}
    (h : ContinuousOn f (Icc b T)) : MemLp f 2 (volume.restrict (Ioo b T)) := by
  have hm : MemLp f 2 (volume.restrict (Icc b T)) := by
    exact (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable measurableSet_Icc)).mpr
      ((h.norm.pow 2).integrableOn_compact isCompact_Icc)
  exact hm.mono_measure (Measure.restrict_mono_set _ Ioo_subset_Icc_self)

theorem active_path (s : ScalarSegment l ν b T F x α β)
    (ha : Continuous α) (hb : Continuous β)
    (ka : tsupport α ⊆ Icc b T) (kb : tsupport β ⊆ Icc b T) :
    ∃ r : Free.ActiveSegment c ν b T F x α β,
      r.U = fun t => (l.motion α β s.z t).val 0 := by
  let u := l.motion α β s.z
  let vort := fun t => s.z t + β t • l.scalar.value
  have hvort : ContinuousOn vort (Icc b T) :=
    s.continuous.add (hb.continuousOn.smul (continuousOn_const (c := l.scalar.value)))
  have hpair : ContinuousOn (fun t => (α t, β t, vort t)) (Icc b T) :=
    ha.continuousOn.prodMk (hb.continuousOn.prodMk hvort)
  have hu : ContinuousOn u (Icc b T) := by
    have h := (l.velocity.continuous_recover w.mean.dom.curl_bijective).comp_continuousOn hpair
    unfold u TraceLifts.motion
    simpa only [Function.comp_def,vort] using h
  have he (t : ℝ) (hat : α t = 0) (hbt : β t = 0) :
      (u t).val 0 = val Ω (reconstruction w.mean.dom.curl_bijective (s.z t)) := by
    unfold u TraceLifts.motion
    rw [hat,hbt,zero_smul,add_zero]
    exact l.velocity.recover_zero w.mean.dom.curl_bijective (s.z t)
  have h₀ := zero_before hb kb b le_rfl
  have huv : ContinuousOn (fun t => (u t).val) (Icc b T) :=
    continuous_subtype_val.comp_continuousOn hu
  have hc : ContinuousOn (fun t => (u t).val 0) (Icc b T) :=
    (coord Ω 0).continuous.comp_continuousOn huv
  refine ⟨⟨fun t => (u t).val 0,u,vort,fun i t => s.D i t + β t • l.scalar.grad i,?_,?_,
    hc,
    path_square_integrable hu,fun _ _ => rfl,fun t _ => l.velocity.recover_curl w.mean.dom.curl_bijective (α t) (β t) (vort t),
    hvort,?_,fun t _ => l.velocity.recover_normal w.mean.dom.curl_bijective (α t) (β t) (vort t),?_,s.momentum⟩,
    rfl⟩
  · rw [he b (zero_before ha ka b le_rfl) h₀,s.initial,reconstruction_curl]
  · simp [vort,h₀,s.initial]
  · intro i
    exact (s.energy i).add (path_square_integrable (f := fun t => β t • l.scalar.grad i) (hb.continuousOn.smul (continuousOn_const (c := l.scalar.grad i))))
  · filter_upwards [s.homogeneous] with t ht
    exact (l.scalar.add_zero_trace (β t) (s.z t) (fun i => s.D i t)).mpr ht

end ScalarSegment
end LocalizedBoundary
