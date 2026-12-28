module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallDensity
public import Planar.InteriorProof.WallFlux
public import PDE.Analysis.MeasureTheory.Lp.Continuous

/-!
# Density on the parameter circle

The inverse conformal map recovers the argument except at the seam.
Multiples of the torsion function prescribe arbitrary smooth multiples
of a nonvanishing wall derivative. Testing the pushed-forward density
against compactly supported functions proves density of the range.
-/

@[expose] public noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ D : Set Plane}

theorem angular_inverse (dom : Domain Ω Γ) (G : WallGeometry Ω)
    (hc : AngularParametrized Ω G.γ) : ∃ q : Plane → WallParameter,
      Measurable q ∧ ∀ᵐ t ∂angularMeasure, q (G.γ t.val) = t := by
  obtain ⟨F,hF,ha,hb,he⟩ := hc
  let d : DiscMap Ω := ⟨F,ha,hb⟩
  obtain ⟨J,hJ,_,hi,_⟩ := d.dirichlet_inverse dom dom.dirichlet_solver
  have hid : EqOn (J ∘ F) id (Metric.ball 0 1) := fun _ hx => hi.2 hx
  have hcl := hid.closure (hJ.continuous.comp hF.continuous) continuous_id
  rw [closure_ball _ one_ne_zero] at hcl
  let q (x : Plane) := (⟨(J (HalfPlane.plane.symm x)).arg, (Complex.neg_pi_lt_arg _).le,
    Complex.arg_le_pi _⟩ : WallParameter)
  refine ⟨q,(Complex.measurable_arg.comp
    (hJ.continuous.comp HalfPlane.plane.symm.continuous).measurable).subtype_mk,?_⟩
  let a : WallParameter := ⟨-Real.pi, left_mem_Icc.mpr (by linarith [Real.pi_pos])⟩
  have hae : ∀ᵐ t ∂angularMeasure, t ≠ a := by simp [ae_iff]
  filter_upwards [hae] with t ht
  have ht' : -Real.pi < t.val :=
    lt_of_le_of_ne t.property.1 fun h => ht (Subtype.ext h.symm)
  apply Subtype.ext
  have hj : J (F (Complex.exp (t.val * Complex.I))) = Complex.exp (t.val * Complex.I) :=
    hcl (mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I _).le)
  simp only [q,he,ContinuousLinearEquiv.symm_apply_apply,hj,Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self _).mpr
  exact ⟨ht',by linarith [t.property.2]⟩

theorem WallGeometry.normal_continuous (G : WallGeometry Ω) {v : Plane → ℝ}
    (hv : ContDiff ℝ ∞ v) : Continuous (G.normalDerivative v) := by
  have h : Continuous (fun t : WallParameter => deriv G.γ t.val) :=
    (G.regular.continuous_deriv le_rfl).comp continuous_subtype_val
  have k : Continuous (fun t : WallParameter => Extension.field v (G.γ t.val)) :=
    (Extension.field_smooth hv).continuous.comp (G.regular.continuous.comp continuous_subtype_val)
  apply Continuous.div _ G.speed_continuous (fun t => (G.speed_pos t).ne')
  exact (h.fst.mul k.fst).add (h.snd.mul k.snd)

theorem WallGeometry.wall_derivative (G : WallGeometry Ω) {v : Plane → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ frontier Ω, v x = 0) (t : ℝ) :
    Transit.area (Extension.field v (G.γ t)) (deriv G.γ t) = 0 := by
  have he : v ∘ G.γ = fun _ => 0 := funext fun s => hw _ (G.onWall s)
  have hh := ((hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (G.regular.differentiable (by simp) t).hasDerivAt)
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const t (0 : ℝ))
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates] at hz
  simp only [smul_eq_mul] at hz
  unfold Transit.area Extension.field
  dsimp
  linarith

theorem WallGeometry.normal_sq (G : WallGeometry Ω) {v : Plane → ℝ}
    (hv : ContDiff ℝ ∞ v) (hw : ∀ x ∈ frontier Ω, v x = 0) (t : WallParameter) :
    (G.normalDerivative v t)^2 = ‖turn (Spatial.gradient v (G.γ t.val))‖^2 := by
  rw [normalDerivative,div_pow,div_eq_iff (pow_ne_zero 2 (G.speed_pos t).ne')]
  have hn (x : Plane) : 0 ≤ Profile.sq x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [WallGeometry.speed,Real.sq_sqrt (hn _)]
  have hz := G.wall_derivative hv hw t.val
  simp [Transit.area,Extension.field] at hz
  simp [Profile.sq,Transit.dot,Extension.field,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  linear_combination (fderiv ℝ v (G.γ t.val) (0,1) * (deriv G.γ t.val).2 +
      (deriv G.γ t.val).1 * fderiv ℝ v (G.γ t.val) (1,0)) * hz

theorem WallTraceExtension.dense (dom : Domain Ω Γ) {G : WallGeometry Ω}
    {K : Scalar Ω →L[ℝ] WallL2} (hk : WallTraceExtension G K)
    (hc : AngularParametrized Ω G.γ) : DenseRange K := by
  obtain ⟨q,hq,hinv⟩ := angular_inverse dom G hc
  obtain ⟨u,hu,hw,_,_,hn⟩ := dom.torsion
  let θ : WallParameter → Plane := fun t => G.γ t.val
  have ht : Measurable θ := (G.regular.continuous.comp continuous_subtype_val).measurable
  let b := G.normalDerivative u
  have hm : MemLp b 2 angularMeasure :=
    (G.normal_continuous hu).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (t) : b t ≠ 0 := by
    intro h
    have hs := G.normal_sq hu hw t
    rw [show G.normalDerivative u t = 0 from h] at hs
    have hz : turn (Spatial.gradient u (G.γ t.val)) = 0 :=
      norm_eq_zero.mp (by nlinarith)
    have h0 := congrArg (fun z : Vec => z 0) hz
    have h1 := congrArg (fun z : Vec => z 1) hz
    simp at h0 h1
    apply hn _ (G.onWall t.val)
    ext i
    fin_cases i <;> simp [h0,h1]
  change Dense (K.range : Set WallL2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro h hh
  let μ := Measure.map θ angularMeasure
  let g (x : Plane) := b (q x) * h (q x)
  have hgm : Measurable g :=
    ((G.normal_continuous hu).measurable.comp hq).mul ((Lp.stronglyMeasurable h).measurable.comp hq)
  have hi : Integrable g μ := by
    apply (integrable_map_measure hgm.aestronglyMeasurable ht.aemeasurable).mpr
    apply (hm.integrable_mul (Lp.memLp h)).congr
    filter_upwards [hinv] with t he
    simp [g,θ,he]
  have hz : ∀ᵐ x ∂μ, x ∈ univ → g x = 0 := by
    apply isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _)
    intro φ hφ _ _
    let v := φ * u
    have hv : ContDiff ℝ ∞ v := hφ.mul hu
    have hw' (x) (hx : x ∈ frontier Ω) : v x = 0 := by simp [v,hw x hx]
    have hm' : MemLp (planarLap v) 2 (volume.restrict Ω) :=
      (planarLap_smooth hv).continuous.continuousOn.memLp_of_subset_isCompact
        dom.bounded.isCompact_closure dom.isOpen.measurableSet subset_closure
    have hp := Submodule.inner_left_of_mem_orthogonal
      (show K (hm'.toLp _) ∈ K.range from ⟨_,rfl⟩) hh
    rw [L2.inner_def] at hp
    unfold μ
    change (∫ x, (φ • g) x ∂Measure.map θ angularMeasure) = 0
    rw [integral_map ht.aemeasurable (hφ.continuous.measurable.smul hgm).aestronglyMeasurable]
    refine Eq.trans (integral_congr_ae ?_) hp
    filter_upwards [hinv,hk hv hw' hm'.coeFn_toLp] with t he hk'
    have hd : fderiv ℝ v (G.γ t.val) = φ (G.γ t.val) • fderiv ℝ u (G.γ t.val) := by
      simp [v,fderiv_mul (hφ.differentiable (by simp) _) (hu.differentiable (by simp) _),
        hw _ (G.onWall _)]
    simp [g,θ,he,hk',b,WallGeometry.normalDerivative,Transit.dot,Extension.field,hd]
    ring
  have hze := ae_of_ae_map ht.aemeasurable (hz.mono fun _ hx => hx (mem_univ _))
  apply Lp.ext
  filter_upwards [hinv,hze,Lp.coeFn_zero ℝ 2 angularMeasure] with t ht hz' h0
  change b (q (G.γ t.val)) * h (q (G.γ t.val)) = 0 at hz'
  rw [ht] at hz'
  exact ((mul_eq_zero.mp hz').resolve_left (hb t)).trans h0.symm

end Planar.Interior
