module
public import SingleControl.HeightTopologyCombination
public import SingleControl.MotionUnique

/-! # Pure normal boundary flux with two independent amplitudes -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


/-- An actual two-profile trajectory with zero trace and zero force. -/
abbrev Flow (p : Densities c) (q : ℝ → ℝ) (ν T : ℝ) (α β : ℝ → ℝ) :=
  Trajectory p q 0 ν T 0 α β

open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Wall.Kinetic
open MeasureTheory Planar.InletProof
open scoped InnerProductSpace

namespace Flow
variable {q α β : ℝ → ℝ} {ν T : ℝ} (m : Flow p q ν T α β) {a b : ℝ} {P : ℝ → H Ω}

open Wall.Motion

def grad (t : ℝ) : H Ω := Wall.Kinetic.vectorField (fun i => m.Dω i t)

theorem grad_ae (t : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ i, m.grad t x i = m.Dω i t x :=
  Wall.Kinetic.vectorField_ae _

theorem grad_memLp {a : ℝ} (ha : 0 < a) :
    MemLp m.grad 2 (volume.restrict (Icc a T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact Wall.Kinetic.vectorField_memLp (m.curl_energy a ha)

private theorem parts_of_row {G : H Ω} {w : Scalar Ω} (i : Fin 2)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) (hk : HasCompactSupport q)
    (h : (∫ x in Ω, w x * fderiv ℝ q x (axis i) + G x i * q x) = 0) :
    Parts w G i q := by
  have hf : MemLp (fun x => fderiv ℝ q x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  have hi := (Lp.memLp w).integrable_mul hf
  have hj := ((Lp.memLp G).eval_piLp i).integrable_mul (hq.continuous.memLp_of_hasCompactSupport (p := 2) hk)
  exact add_eq_zero_iff_eq_neg.mp ((integral_add hi hj).symm.trans h)

theorem ambient :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Ambient (m.ω t) (m.grad t) := by
  filter_upwards [m.vorticity] with t ht
  intro i f hf hk
  apply parts_of_row i hf hk
  refine Eq.trans (integral_congr_ae ?_) ((ht i f hf hk).trans ?_)
  · filter_upwards [m.grad_ae t] with x hx using by rw [hx]
  simp only [Pi.zero_apply,mul_zero,integral_zero]

theorem interior :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), Interior (m.ω t) (m.grad t) := by
  filter_upwards [m.ambient] with t ht
  exact fun i f hf hk _ => ht i f hf hk

theorem velocity_four {C : ℝ} (hC : ScalarLady Ω C) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Fourth Ω (⇑(m.U t)) (4*C * ‖m.U t‖ * ‖m.u t‖) := by
  rw [← m.value t ht]
  exact hC.velocity _

/-- The nonlinear flux is formed from the actual velocity and vorticity. -/
structure Transport (P : ℝ → H Ω) : Prop where
  product : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Product (m.ω t) (m.U t) (P t)
  local_energy : ∀ a : ℝ, 0 < a → MemLp P 2 (volume.restrict (Icc a T))

theorem transport (dom : Domain Ω Γ) : ∃ P : ℝ → H Ω, m.Transport P := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  have hU := (m.continuous.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hz := (m.curl_continuous.mono Ioo_subset_Ioc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ p, Product (m.ω t) (m.U t) p := by
    filter_upwards [m.interior,ae_restrict_mem measurableSet_Ioo] with t hr ht
    exact product_exists (hC.estimate _ _ hr).mem (m.velocity_four hC (Ioo_subset_Ioc_self ht)).mem
  obtain ⟨P,hP,he⟩ := measurable_product hU hz hp
  refine ⟨P,he,?_⟩
  intro a ha
  have hQ : AEStronglyMeasurable P (volume.restrict (Icc a T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hP.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left ha.le))
  have hc : ContinuousOn m.ω (Icc a T) :=
    m.curl_continuous.mono fun _ ht => ⟨ha.trans_le ht.1,ht.2⟩
  have hz' : MemLp m.ω 2 (volume.restrict (Icc a T)) :=
    hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hi : IntegrableOn (fun t => ‖m.u t‖ * (‖m.ω t‖ + ‖m.grad t‖)) (Icc a T) :=
    (mem_positive m.energy ha).norm.integrable_mul (hz'.norm.add (m.grad_memLp ha).norm)
  have hj : ContinuousOn (fun t => (C * ‖m.ω t‖) * (4*C * ‖m.U t‖)) (Icc a T) :=
    (continuousOn_const.mul hc.norm).mul (continuousOn_const.mul
      (m.continuous.mono (Icc_subset_Icc_left ha.le)).norm)
  apply (memLp_two_iff_integrable_sq_norm hQ).mpr
  refine (hi.mul_continuousOn hj isCompact_Icc).mono' (hQ.norm.pow 2) ?_
  filter_upwards [restrict_positive he ha,restrict_positive (m.interior) ha,
    ae_restrict_mem measurableSet_Icc] with t ht hw hmem
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (ht.bound (hC.estimate _ _ hw)
    (m.velocity_four hC ⟨ha.trans_le hmem.1,hmem.2⟩)).trans_eq ?_
  ring

def fluxField (P : ℝ → H Ω) (t : ℝ) : H Ω := P t - ν • m.grad t

theorem flux_energy (hp : m.Transport P) (ha : 0 < a) :
    MemLp (m.fluxField P) 2 (volume.restrict (Icc a T)) :=
  (hp.local_energy a ha).sub ((m.grad_memLp ha).const_smul ν)

theorem diffusion_integrable (v : TestSpace Ω) (t : ℝ) (i : Fin 2) :
    IntegrableOn (fun x => m.Dω i t x * fderiv ℝ (representative Ω v) x (axis i)) Ω := by
  obtain ⟨hq,hk,_⟩ := representative_represents v
  have hf : MemLp (fun x => fderiv ℝ (representative Ω v) x (axis i)) 2 (volume.restrict Ω) :=
    ((hq.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ _)
  exact (Lp.memLp _).integrable_mul hf

theorem gradient_pair (q : TestSpace Ω) (t : ℝ) :
    ⟪testGrad Ω q,m.grad t⟫_ℝ =
      ∑ i : Fin 2, (∫ x in Ω, m.Dω i t x * fderiv ℝ (representative Ω q) x (axis i)) := by
  obtain ⟨h,k,_⟩ := representative_represents q
  have hg : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ h k
  rw [L2.inner_def,← integral_finsetSum _ (fun i _ => m.diffusion_integrable q t i)]
  apply integral_congr_ae
  filter_upwards [m.grad_ae t,hg] with x hx hq
  rw [hq]
  simp [PiLp.inner_apply,Fin.sum_univ_two,hx,axis]

end Flow
end SingleControl.HeightTopology
