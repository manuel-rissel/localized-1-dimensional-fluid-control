module
public import SingleControl.ConeFrameDepth

/-! # Injectivity of the normal coordinates across a full period -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000


variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w : WallMotion dom} {L : ℝ} {f : Frame L}

theorem frame_local_inverse (f : Frame L) {s d : ℝ} (hj : 0 < f.J s d) :
    map f.map (𝓝 (s,d)) = 𝓝 (f.chart s d) ∧
    ∃ g : Plane → Plane, ∀ᶠ y in 𝓝 (s,d), g (f.map y) = y := by
  have hF : ContDiff ℝ ∞ f.map := (f.smooth_point.comp contDiff_fst).sub
    (contDiff_snd.smul (f.smooth_normal.comp contDiff_fst))
  have hdet : (fderiv ℝ f.map (s,d)).det ≠ 0 := (f.jacobian s d).trans_ne hj.ne'
  let A := (fderiv ℝ f.map (s,d)).toContinuousLinearEquivOfDetNeZero hdet
  have hd : HasFDerivAt f.map (A : Plane →L[ℝ] Plane) (s,d) := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ f.map (s,d) from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (f.diff _).hasFDerivAt
  have he := hF.contDiffAt.hasStrictFDerivAt' hd (by simp)
  exact ⟨he.map_nhds_eq_of_equiv,_,he.eventually_left_inverse⟩

private def Separate (f : Frame L) (d s : Plane) :=
  f.chart s.1 d.1 = f.chart s.2 d.2 → f.point s.1 = f.point s.2 ∧ d.1 = d.2

private theorem separated (r : WallOrbit w f) (s t : ℝ) :
    ∀ᶠ z : Plane × Plane in 𝓝 ((0,0),(s,t)), Separate f z.1 z.2 := by
  let p (z : Plane × Plane) := (z.2.1,z.1.1)
  have hp : Continuous p := continuous_snd.fst.prodMk continuous_fst.fst
  by_cases he : f.point s = f.point t
  · let q (z : Plane × Plane) := (z.2.2 + (s-t),z.1.2)
    have hq : Continuous q := (continuous_snd.snd.add continuous_const).prodMk continuous_fst.snd
    obtain ⟨g,hg⟩ := (frame_local_inverse f (d := 0) (s := s) (by simp [Frame.J])).2
    have hqt : Tendsto q (𝓝 ((0,0),(s,t))) (𝓝 (s,0)) := by
      simpa [q] using hq.tendsto ((0,0),(s,t))
    filter_upwards [(hp.tendsto ((0,0),(s,t))).eventually hg,hqt.eventually hg] with z hz hz'
    intro hi
    have hmap : f.map (p z) = f.map (q z) := hi.trans (r.shift he _ _).symm
    have heq : p z = q z := hz.symm.trans ((congrArg g hmap).trans hz')
    have hx : z.2.1 = z.2.2 + (s-t) := congrArg Prod.fst heq
    exact ⟨by rw [hx]; simpa using r.shift he z.2.2 0,congrArg Prod.snd heq⟩
  · let q (z : Plane × Plane) := (z.2.2,z.1.2)
    have hq : Continuous q := continuous_snd.snd.prodMk continuous_fst.snd
    have hi : f.map (p ((0,0),(s,t))) ≠ f.map (q ((0,0),(s,t))) := by
      simpa [p,q,Frame.map] using he
    have hu : ∀ᶠ z in 𝓝 ((0,0),(s,t)), f.map (p z) ≠ f.map (q z) :=
      (isClosed_eq (f.cmap.comp hp) (f.cmap.comp hq)).isOpen_compl.mem_nhds hi
    exact hu.mono fun _ hz heq => False.elim (hz heq)

/-- Uniform injectivity includes pairs of labels approaching opposite
ends of the period and depths on either side of zero. -/
theorem WallOrbit.embedding (r : WallOrbit w f) :
    ∃ R > 0, InjOn f.map (Ico 0 L ×ˢ Icc (-R) R) := by
  have he : ∀ᶠ d : Plane in 𝓝 (0,0), ∀ s ∈ Icc 0 L ×ˢ Icc 0 L, Separate f d s :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (fun s _ => separated r s.1 s.2)
  obtain ⟨R,hR,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨R/2,half_pos hR,?_⟩
  rintro ⟨s,d⟩ ⟨hs,hd⟩ ⟨t,e⟩ ⟨ht,he⟩ h
  have hd' : |d| ≤ R/2 := abs_le.mpr hd
  have he' : |e| ≤ R/2 := abs_le.mpr he
  have hdist : dist (d,e) ((0,0) : Plane) < R := by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    exact ⟨hd'.trans_lt (half_lt_self hR),he'.trans_lt (half_lt_self hR)⟩
  obtain ⟨h₁,h₂⟩ := hh hdist (s,t) ⟨Ico_subset_Icc_self hs,Ico_subset_Icc_self ht⟩ h
  exact Prod.ext (r.inj hs ht h₁) h₂

/-- All labels can be reduced to the canonical half-open period. -/
theorem reduce_label (f : Frame L) (s d : ℝ) :
    f.chart (toIcoMod f.length 0 s) d = f.chart s d := by
  have hp : Function.Periodic (fun t => f.chart t d) L := fun _ => f.add_period _ _
  have he := hp.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact he.symm

end SingleControl.Cone.Rough
