module
public import SingleControl.MotionUniqueFields
public import SingleControl.MotionUniqueProduct
public import PDE.Analysis.MeasureTheory.Lp.Continuous

/-!
# Positive-time fluxes of the given physical motion

The vorticity and velocity products are square-integrable in space and
time on each positive interval. This upgrades the scalar test identities
to pairings with a single Bochner-integrable flux.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)

open Kinetic

variable {a : ℝ}

theorem restrict_positive {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), P t)
    (ha : 0 < a) : ∀ᵐ t ∂volume.restrict (Icc a T), P t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ha.le) h

theorem mem_positive {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (h : MemLp f 2 (volume.restrict (Ioo (0:ℝ) T))) (ha : 0 < a) :
    MemLp f 2 (volume.restrict (Icc a T)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact h.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left ha.le))

theorem velocity_four {C : ℝ} (hC : ScalarLady Ω C) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Fourth Ω (⇑(m.U t)) (4*C * ‖m.U t‖ * ‖m.u t‖) := by
  rw [← m.value t ht]
  exact hC.velocity _

/-- The nonlinear flux is formed from the actual velocity and vorticity. -/
structure Transport (P : ℝ → H Ω) : Prop where
  product : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Product (m.vort t) (m.U t) (P t)
  local_energy : ∀ a : ℝ, 0 < a → MemLp P 2 (volume.restrict (Icc a T))

theorem transport (dom : Domain Ω Γ) : ∃ P : ℝ → H Ω, m.Transport P := by
  obtain ⟨C,hC⟩ := scalar_lady dom
  have hU := (m.continuous.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hz := (m.curl_continuous.mono Ioo_subset_Ioc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hp : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ p, Product (m.vort t) (m.U t) p := by
    filter_upwards [m.vort_interior dom,ae_restrict_mem measurableSet_Ioo] with t hr ht
    exact product_exists (hC.estimate _ _ hr).mem (m.velocity_four hC (Ioo_subset_Ioc_self ht)).mem
  obtain ⟨P,hP,he⟩ := measurable_product hU hz hp
  refine ⟨P,he,?_⟩
  intro a ha
  have hQ : AEStronglyMeasurable P (volume.restrict (Icc a T)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hP.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo_left ha.le))
  have hc : ContinuousOn m.vort (Icc a T) :=
    m.curl_continuous.mono fun _ ht => ⟨ha.trans_le ht.1,ht.2⟩
  have hz' : MemLp m.vort 2 (volume.restrict (Icc a T)) :=
    hc.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  have hi : IntegrableOn (fun t => ‖m.u t‖ * (‖m.vort t‖ + ‖m.vortGradient t‖)) (Icc a T) :=
    (mem_positive m.energy ha).norm.integrable_mul (hz'.norm.add (m.vortGradient_memLp ha).norm)
  have hj : ContinuousOn (fun t => (C * ‖m.vort t‖) * (4*C * ‖m.U t‖)) (Icc a T) :=
    (continuousOn_const.mul hc.norm).mul (continuousOn_const.mul
      (m.continuous.mono (Icc_subset_Icc_left ha.le)).norm)
  apply (memLp_two_iff_integrable_sq_norm hQ).mpr
  refine (hi.mul_continuousOn hj isCompact_Icc).mono' (hQ.norm.pow 2) ?_
  filter_upwards [restrict_positive he ha,restrict_positive (m.vort_interior dom) ha,
    ae_restrict_mem measurableSet_Icc] with t ht hw hmem
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (ht.bound (hC.estimate _ _ hw)
    (m.velocity_four hC ⟨ha.trans_le hmem.1,hmem.2⟩)).trans_eq ?_
  ring

def totalFlux (P : ℝ → H Ω) (t : ℝ) : H Ω :=
  P t - ν • m.vortGradient t + turnField Ω (F t)

variable {P Q : ℝ → H Ω}

theorem totalFlux_memLp (hp : m.Transport P) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (ha : 0 < a) : MemLp (m.totalFlux P) 2 (volume.restrict (Icc a T)) :=
  ((hp.local_energy a ha).sub ((m.vortGradient_memLp ha).const_smul ν)).add
    ((mem_positive hf ha).continuousLinearMap_comp (turnField Ω))

theorem gradient_pair (q : TestSpace Ω) (t : ℝ) :
    ⟪testGrad Ω q,m.vortGradient t⟫_ℝ =
      ∑ i : Fin 2, (∫ x in Ω, m.Dvort i t x * fderiv ℝ (representative Ω q) x (axis i)) := by
  obtain ⟨h,k,_⟩ := representative_represents q
  have hg : ⇑(testGrad Ω q) =ᵐ[volume.restrict Ω] gradient (representative Ω q) :=
    gradTest_ae Ω _ h k
  rw [L2.inner_def,← integral_finsetSum _ (fun i _ => m.diffusion_integrable q t i)]
  apply integral_congr_ae
  filter_upwards [m.vortGradient_ae t,hg] with x hx hq
  rw [hq]
  simp [PiLp.inner_apply,Fin.sum_univ_two,hx,axis]

theorem totalFlux_pair (hp : m.Transport P) (q : TestSpace Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), m.curlFlux q t = ⟪testGrad Ω q,m.totalFlux P t⟫_ℝ := by
  filter_upwards [hp.product] with t ht
  rw [curlFlux,totalFlux,inner_add_right,inner_sub_right,real_inner_smul_right,m.gradient_pair]
  have he : (∫ x in Ω, ⟪testGrad Ω q x,m.vort t x • m.U t x⟫_ℝ) = ⟪testGrad Ω q,P t⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with x hx using by rw [hx]
  rw [he]

theorem flux_increment (dom : Domain Ω Γ) (hp : m.Transport P)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (q : TestSpace Ω)
    (ha : 0 < a) (haT : a < T) {t : ℝ} (ht : t ∈ Icc a T) :
    ⟪q.val,m.vort t - m.vort a⟫_ℝ = ⟪testGrad Ω q,∫ s in a..t, m.totalFlux P s⟫_ℝ := by
  have hi : IntervalIntegrable (m.totalFlux P) volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set ((m.totalFlux_memLp hp hf ha).integrable (by norm_num))
        (Icc_subset_Icc_right ht.2))
  rw [m.curl_increment dom hf q ha haT ht]
  refine Eq.trans ?_ ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi)
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    (restrict_positive (m.totalFlux_pair hp q) ha)

end SingleControl.Wall.Motion
