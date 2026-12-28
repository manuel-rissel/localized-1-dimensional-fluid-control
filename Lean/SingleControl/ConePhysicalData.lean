module
public import SingleControl.ConePhysicalFlux
public import SingleControl.ConeRates

/-! # Uniform velocity bounds and arclength data for smooth boundary families -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 590000
open Planar.ArcControl Planar.WallData
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {h : Domain Ω Γ}
  {ν K T M : ℝ} {r₀ : Scalar Ω} {r : ℝ → Scalar Ω} {R F : ℝ → H Ω}
  {Z u : ℝ → H1 Ω} {N φ : ℝ → Plane → ℝ}
  {g : Signals c T} {f : Lp (H Ω) 2 (time T)} {l : VelocityInterpolation Ω K}
  {Q : Type*} [TopologicalSpace Q] {d : Data Q} {p : Q}

theorem joint_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] {J : Set ℝ} (hk : IsCompact J)
    (hm : ∀ᵐ x ∂μ, x ∈ J) {u : Q × ℝ → E} (hu : Continuous u) :
    ∃ U : Q → Lp E 2 μ, Continuous U ∧ ∀ p, ⇑(U p) =ᵐ[μ] fun t => u (p,t) := by
  obtain ⟨a,ha,hk',_,he,_⟩ := smooth_restriction hk
    isOpen_univ (subset_univ _) (f := fun _ => 1) contDiffOn_const
  have hc : Continuous (fun z : Q × ℝ => a z.2 • u z) :=
    (ha.continuous.comp continuous_snd).smul hu
  obtain ⟨U,hU,he',_⟩ := Time.of_joint μ hc hk'.isCompact
    (fun _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_smul])
  refine ⟨U,hU,fun p => ?_⟩
  filter_upwards [he' p,hm] with x hx hi
  rw [hx,he hi,one_smul]

theorem arc_signals (c : Arcs Ω Γ) (T : ℝ) {u : (Q × ℝ) × Plane → ℝ}
    (hu : Continuous u) :
    ∃ g : Q → Signals c T, Continuous g ∧
      ∀ p, ∀ᵐ t ∂time T, ⇑(g p t) =ᵐ[Inlet.ds c] fun y => u ((p,t),c.ξ y) := by
  have hm : ∀ᵐ y ∂Inlet.ds c, y ∈ Icc 0 c.L ∪ Icc c.d c.e := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (Planar.ArcControl.region c) from
        measurableSet_Ioo.union measurableSet_Ioo)] with y hy
    exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self hy
  have hc : Continuous (fun z : (Q × ℝ) × ℝ => u (z.1,c.ξ z.2)) :=
    hu.comp (continuous_fst.prodMk (c.smooth.continuous.comp continuous_snd))
  obtain ⟨G,hG,he⟩ := joint_on_compact (Inlet.ds c) (isCompact_Icc.union isCompact_Icc) hm hc
  obtain ⟨g,hg,hg'⟩ := joint_on_compact (time T) isCompact_Icc (ae_restrict_mem measurableSet_Icc) hG
  refine ⟨g,hg,fun p => ?_⟩
  filter_upwards [hg' p] with t ht
  rw [ht]
  exact he _



private theorem point_bound (h : Domain Ω Γ) {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (C : ℝ) (hC : ∀ A : ScalarMap h, ∀ᵐ x ∂volume.restrict Ω,
      ‖curlVelocity h (sample h 2 A) x‖ ≤ C * ‖A‖) :
    ∀ᵐ x ∂volume.restrict Ω, ‖(potential h hψ).val 0 x‖ ≤
      ‖restrictTo h (stream_smooth hψ).continuous‖ + C * ‖restrictTo h (lap_smooth hψ).continuous‖ := by
  let A := restrictTo h (lap_smooth hψ).continuous
  let Y := restrictTo h (stream_smooth hψ).continuous
  have he : (potential h hψ).val 0 = sample h 2 Y - curlVelocity h (sample h 2 A) := by
    have he' : (jet h hψ).val 0 = sample h 2 Y :=
      Lp.ext ((jet_value h hψ).trans (read_ae h (stream_smooth hψ).continuous).symm)
    rw [← he']
    rfl
  filter_upwards [sample_bound h Y,hC A,Lp.coeFn_sub (sample h 2 Y) (curlVelocity h (sample h 2 A))]
    with x h₁ h₂ h₃
  rw [he,h₃,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)


private theorem velocity_of_bound {W : ℝ → H Ω} (hw : Continuous W)
    {a : ℝ → ℝ} (ha : Continuous a) (hb : ∀ t, ∀ᵐ x ∂volume.restrict Ω, ‖W t x‖ ≤ a t)
    (T : ℝ) : ∃ M ≥ 0, Velocity T M W := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.continuousOn (s := Icc 0 T))
  refine ⟨max M 0,le_max_right _ _,hw.aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (hb t).mono fun _ hx =>
    hx.trans ((le_abs_self _).trans ((hM t ht).trans (le_max_left _ _)))

private theorem normal_continuous (d : Data Q) (h : Domain Ω Γ) (p : Q) :
    Continuous (normalPart (d.fields h p).U) := by
  have hh : Continuous (fun t => potential h (d.smooth p t)) :=
    (d.potential_continuous h).comp (f := fun t : ℝ => (p,t)) (continuous_const.prodMk continuous_id)
  exact ((coord Ω 0).continuous.comp (continuous_subtype_val.comp hh))

theorem data_field (d : Data Q) (h : Domain Ω Γ) (p : Q) (T : ℝ) :
    ∃ M ≥ 0, Velocity T M (normalPart (d.fields h p).U) := by
  refine (biot_bound h).elim ?_
  intro C hC
  let Y (t : ℝ) := restrictTo h (stream_smooth (d.smooth p t)).continuous
  let A (t : ℝ) := restrictTo h (lap_smooth (d.smooth p t)).continuous
  have hY : Continuous Y :=
    (joint_restrict h (fun y : Q × ℝ => (stream_smooth (d.smooth y.1 y.2)).continuous)
      d.velocity).comp (f := fun t : ℝ => (p,t)) (continuous_const.prodMk continuous_id)
  have hA : Continuous A :=
    (joint_restrict h (fun y : Q × ℝ => (lap_smooth (d.smooth y.1 y.2)).continuous)
      d.lap).comp (f := fun t : ℝ => (p,t)) (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun t => ‖Y t‖ + C * ‖A t‖) :=
    hY.norm.add (continuous_const.mul hA.norm)
  exact velocity_of_bound (normal_continuous d h p) hc
    (fun t => point_bound h (d.smooth p t) C hC) T
end SingleControl.Cone.Rough
