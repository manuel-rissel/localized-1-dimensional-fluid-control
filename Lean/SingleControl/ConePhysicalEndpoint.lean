module
public import SingleControl.ConeActive
public import SingleControl.Evolution
public import Boundary.ControlledScalar

/-! # From variational trajectories to actual one-profile endpoints -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 720000
open Planar.ArcControl Planar.InletProof
variable [pa : GatePair]
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {d : Chart Ω (frontier Ω)} {w : HarmonicLifts d} {j : TraceLifts w}
  {ν K T M s D : ℝ} {F Z : ℝ → H Ω} {x : X Ω}
  {α β φ : ℝ → ℝ} {g : Signals c D} {l : VelocityInterpolation Ω K}
variable {w₀ : H Ω} {v : V Ω T} {U : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)}
  {G : Lp (H1 Ω) 2 (time T)} {q : Signals c T}

omit pa in
theorem arc_off (h : Domain Ω Γ) (hα : Continuous α) (hα' : tsupport α ⊆ Icc s T)
    (hq : ∀ᵐ t ∂time T, ⇑(q t) =ᵐ[Inlet.ds c] fun y => α t * φ y) (he : s ≤ T) :
    ∀ᵐ t ∂time s, wallSignal h c T q t = 0 := by
  have hc : Icc (0:ℝ) s ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right he
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hc hq,
    ae_restrict_of_ae_restrict_of_subset hc (wallSignal_ae h q),ae_restrict_mem measurableSet_Icc]
    with t ht hw hi
  have hz : q t = 0 := by
    apply Lp.ext
    filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Inlet.ds c)] with y hy hy'
    rw [hy,hy',zero_before hα hα' t hi.2,zero_mul,Pi.zero_apply]
  exact hw.trans (by rw [hz,map_zero])

omit pa in
theorem shift_arc (h : Domain Ω Γ) (hs : 0 ≤ s) (he : s+D ≤ T)
    (hg : ⇑g =ᵐ[time D] fun t => q (s+t)) :
    ⇑(wallSignal h c D g) =ᵐ[time D] fun t => wallSignal h c T q (s+t) := by
  filter_upwards [hg,wallSignal_ae h g,shift_ae hs he (wallSignal_ae h q)] with t ht h₁ h₂
  exact h₁.trans ((congrArg (insertion h c) ht).trans h₂.symm)

theorem active_recovery (j : TraceLifts w) (h : Domain Ω Γ) (hd : c.Aligned d)
    (hφ : SingleControl.Inlet.Trace c φ) (hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ))
    (hν : 0 < ν) (hs : 0 < s) (hD : 0 < D) (he : s+D = T)
    (hα : ContDiff ℝ ∞ α) (hα' : tsupport α ⊆ Icc s T)
    (hf : ⇑f =ᵐ[time T] F)
    (hq : ∀ᵐ t ∂time T, ⇑(q t) =ᵐ[Inlet.ds c] fun y => α t * φ y)
    (b : Solution l ν w₀ (fun t => α t • oneLift j) f (wallSignal h c T q) v U) :
    ∃ y : X Ω, val Ω y = U T ∧ Endpoint d ν T w₀ F (fun _ => 0) (Wall.scale α) (val Ω y) := by
  subst T
  have hsT : s < s+D := lt_add_of_pos_right _ hD
  have h₀ : ∀ᵐ t ∂time s, α t • oneLift j = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [zero_before hα.continuous hα' t ht.2,zero_smul]
  have h₁ := arc_off h hα.continuous hα' hq hsT.le
  let x := strongValue Ω (U s)
  have hx : val Ω x = U s := (b.smoothing h hν le_rfl hs.le hsT.le h₀ h₁).1 s ⟨hs,le_rfl⟩
  have hi : Endpoint d ν s w₀ F (fun _ => 0) (fun _ => 0) (val Ω x) :=
    hx.symm ▸ initial_endpoint b d h hν hs hsT.le h₀ h₁ hf
  have hF := (Lp.memLp f).ae_eq hf
  have hF' := hF.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left hs.le))
  obtain ⟨M,hM,hz⟩ := scaled_bounded j hα.continuous s D
  have hy : (fun t => liftBackground j (fun _ => 0) (Wall.scale α) (s+t)) =ᵐ[time D]
      fun t => α (s+t) • oneLift j := Eventually.of_forall fun _ => scaled_velocity j α _
  obtain ⟨f',hf'⟩ := shift_Lp (D := D) hs.le le_rfl f
  obtain ⟨g,hg⟩ := shift_Lp (D := D) hs.le le_rfl q
  obtain ⟨v',_,hv'⟩ := b.shift h.isOpen hs.le le_rfl hz hy hf' (shift_arc h hs.le le_rfl hg)
  have hg' : ∀ᵐ t ∂time D, ⇑(g t) =ᵐ[Inlet.ds c] fun y => α (s+t) * φ y := by
    filter_upwards [hg,shift_ae hs.le le_rfl hq] with t ht ht' using ht.symm ▸ ht'
  obtain ⟨a,ha⟩ := make_active j hν hD x hF' hα
  have he := active_end a ha h hd hφ hp hν hD hα.continuous hα' hF' hg'
    (hf'.trans (shift_ae hs.le le_rfl hf)) (l := l) (u := v') (U := fun t => U (s+t))
    (hx.symm ▸ hv')
  refine ⟨reconstruction h.curl_bijective (a.z (s+D)),he.symm,?_⟩
  have hβ : Continuous (Wall.scale α) := continuous_const.mul hα.continuous
  have hzero : tsupport (fun _ : ℝ => (0:ℝ)) ⊆ Icc s (s+D) := by simp
  obtain ⟨r,hr⟩ := a.active continuous_const hβ hzero (scale_support hα')
  have hend := r.join hi h.isOpen hs hsT hF (fun _ _ => rfl) (zero_before hβ (scale_support hα'))
  exact hr ▸ hend
end SingleControl.Cone.Rough
