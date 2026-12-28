module
public import SingleControl.ConeProfileLift

/-! # Physical identification for an arbitrary smooth single input -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 700000
open Planar.ArcControl
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {ν T s : ℝ} {F : ℝ → H Ω} {α φ : ℝ → ℝ} {Y Y' : H Ω}
  {d : Chart Ω (frontier Ω)}
variable {h : Domain Ω Γ} {K : ℝ} {l : VelocityInterpolation Ω K} {x : H Ω}
  {w : V Ω T} {U : ℝ → H Ω} {f : Lp (H Ω) 2 (time T)} {q : Signals c T}

def JointTrace (c : Arcs Ω Γ) (φ α : ℝ → ℝ) (q : Signals c T) : Prop :=
  ∀ᵐ t ∂time T, ⇑(q t) =ᵐ[Inlet.ds c] fun y => α t * φ y

theorem joint_trace (hφ : SingleControl.Inlet.Trace c φ) (hα : Continuous α) (T : ℝ) :
    ∃ q : Signals c T, JointTrace c φ α q := by
  let r := (Inlet.trace_Lp hφ).toLp φ
  have he : ⇑r =ᵐ[Inlet.ds c] φ := (Inlet.trace_Lp hφ).coeFn_toLp
  have hm : MemLp (fun t => α t • r) 2 (time T) :=
    (hα.smul continuous_const).continuousOn.memLp_of_subset_isCompact
      isCompact_Icc measurableSet_Icc (Subset.refl _)
  refine ⟨hm.toLp _,?_⟩
  filter_upwards [hm.coeFn_toLp] with t ht
  rw [ht]
  filter_upwards [Lp.coeFn_smul (α t) r,he] with y hy hy'
  rw [hy,Pi.smul_apply,smul_eq_mul,hy']

theorem ProfileLift.velocity (a : ProfileLift p Y) (h : Domain Ω Γ)
    (hα : Continuous α) (T : ℝ) : ∃ M ≥ 0, Velocity T M (fun t => α t • Y) := by
  obtain ⟨u,hu,he⟩ := a.smooth
  obtain ⟨C,hC⟩ := h.bounded.isCompact_closure.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.continuousOn (s := Icc 0 T))
  refine ⟨max B 0 * max C 0,mul_nonneg (le_max_right _ _) (le_max_right _ _),
    (hα.smul continuous_const).aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [Lp.coeFn_smul (α t) Y,he,ae_restrict_mem h.isOpen.measurableSet] with x h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,h₂,norm_smul]
  exact mul_le_mul ((hB t ht).trans (le_max_left _ _))
    ((hC x (subset_closure h₃)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

theorem harmonic_lift (h : Domain Ω Γ) (p : Densities c) : ∃ Y, ProfileLift p Y := by
  have hφ : SingleControl.Inlet.Trace c p.u :=
    ⟨p.smooth_u,p.in_off⟩
  have hne : ∃ y, p.u y ≠ 0 := by
    obtain ⟨y,h₀,h₁⟩ := exists_between c.pos
    exact ⟨y,(p.in_pos _ ⟨h₀,h₁⟩).ne'⟩
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have h' := domain_whole_wall h
  obtain ⟨a⟩ := h'.harmonic_lifts h'.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := a.trace_lifts h' hd.oriented
  exact ⟨oneLift j,profile_lift p hφ hne hd j⟩

/-- One and the same scalar acts on the fixed normal and vorticity
profiles. An arbitrary variational trajectory reaches a terminal
velocity of the one-profile physical problem, with the same force. -/
theorem one_profile_endpoint (h : Domain Ω Γ) (a : ProfileLift p Y)
    (hφ : SingleControl.Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0)
    (hν : 0 < ν) (hs : 0 < s) (hsT : s < T)
    (hα : ContDiff ℝ ∞ α) (hα' : tsupport α ⊆ Icc s T)
    (hf : ⇑f =ᵐ[time T] F) (hq : JointTrace c φ α q)
    (b : Solution l ν x (fun t => α t • Y) f (wallSignal h c T q) w U) :
    ∃ y : X Ω, val Ω y = U T ∧ Wall.Ends p φ ν T x F α y := by
  let pa : GatePair := Wall.pair p hφ hne
  obtain ⟨d,hd⟩ := c.aligned_chart h
  have h' := domain_whole_wall h
  obtain ⟨m⟩ := h'.harmonic_lifts h'.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := m.trace_lifts h' hd.oriented
  have hp : GatePair.trace = Planar.InletProof.pull c ((3/2:ℝ) • φ) := rfl
  have hy := a.unique (profile_lift p hφ hne hd j) h
  subst Y
  refine (active_recovery j h hd hφ hp hν hs (sub_pos.mpr hsT) (add_sub_cancel s T)
    hα hα' hf hq b).elim ?_
  intro y he
  exact ⟨y,he.1,Wall.recover p hφ hne hd he.2⟩

/-- The harmonic field is fixed before all data, including the
vorticity profile. Every nonzero smooth inlet trace and amplitude
with a free initial interval admit the same variational and physical
endpoint in the strong space. -/
theorem one_profile (h : Domain Ω Γ) (p : Densities c) :
    ∃ Y : H Ω, ProfileLift p Y ∧ (∀ Z, ProfileLift p Z → Z = Y) ∧
      ∀ φ, SingleControl.Inlet.Trace c φ → (∃ y, φ y ≠ 0) →
      ∀ ν s T : ℝ, 0 < ν → 0 < s → s < T →
      ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → tsupport α ⊆ Icc s T →
      ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, ∀ hf : MemLp F 2 (time T),
      ∀ K, ∀ l : VelocityInterpolation Ω K,
      ∃ (q : Signals c T) (w : V Ω T) (U : ℝ → H Ω) (y : X Ω),
        JointTrace c φ α q ∧
        Solution l ν x (fun t => α t • Y) (hf.toLp F) (wallSignal h c T q) w U ∧
        val Ω y = U T ∧ Wall.Ends p φ ν T x F α y ∧
        ∀ v W, Solution l ν x (fun t => α t • Y) (hf.toLp F) (wallSignal h c T q) v W →
          EqOn U W (Icc 0 T) ∧ w = v := by
  obtain ⟨Y,hY⟩ := harmonic_lift h p
  refine ⟨Y,hY,fun _ hZ => hZ.unique hY h,?_⟩
  intro φ hφ hne ν s T hν hs hsT α hα hα' x hx F hf K l
  obtain ⟨q,hq⟩ := joint_trace hφ hα.continuous T
  obtain ⟨M,hM,hb⟩ := hY.velocity h hα.continuous T
  refine (solve h hν (hs.trans hsT) l hx hb hM (hf.toLp F) (wallSignal_trace h q)).elim ?_
  intro w hw
  refine hw.elim ?_
  intro U hu
  refine (one_profile_endpoint h hY hφ hne hν hs hsT hα hα' hf.coeFn_toLp hq hu).elim ?_
  intro y hy
  exact ⟨q,w,U,y,hq,hu,hy.1,hy.2,fun _ _ hv => hu.unique hv h hν hb hM⟩
end SingleControl.Cone.Rough
