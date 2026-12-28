module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.Matching
public import Planar.FiniteControls.Family
public import Planar.PeriodicData.Control
public import FlowAnalysis.SmoothVelocityHodge
public import FlowAnalysis.PeriodDifferential

/-! # Smooth comparison vorticities and the physical mean on the torus -/

@[expose] public noncomputable section
namespace Planar.Approximation.Periodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth realize ambient smooth periodic)
open PhysicalPhaseSpace (solenoidalFields smoothStates realize_mem_smoothStates)
open ControlFoundations.PhysicalObservations (strong physical realization mem_strong_iff)
open ControlFoundations.SobolevObservations (H forget variations inclusion inclusion_dense)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedTerminal (observePhase forget_phase)
open AutonomousVorticityEvolution (constantField)
open GlobalVectorCalculus (planarCurl)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1600000

variable {m r : ℕ} {x : L2} {f : ℝ → L2} {T : ℝ}

/-- Smooth scalar vorticities in unit coordinates, encoded as (ω,0).
We use the order m norm on this space only on finite-dimensional sets. -/
def Vorticity (m : ℕ) : Submodule ℝ (Space m) :=
  LinearMap.range ((ofSmooth m).comp RealCurl.smoothOperator)

theorem mem_vorticity_iff (m : ℕ) (w : Space m) :
    w ∈ Vorticity m ↔ ∃ g : SmoothField, PhysicalMean.physicalMean g = 0 ∧
      (∀ p, ((g : Plane → Plane) p).2 = 0) ∧ ofSmooth m g = w := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨RealCurl.smoothOperator v,SmoothVelocityHodge.curlField_mean_zero v,
      fun _ => rfl,rfl⟩
  rintro ⟨g,hg,h₂,rfl⟩
  refine ⟨RealBiotSavart.smoothOperator g,?_⟩
  have he : RealCurl.smoothOperator (RealBiotSavart.smoothOperator g) = g := by
    apply Subtype.ext
    funext p
    apply Prod.ext
    · exact (RealCurl.physicalBiot_curl g (smooth g) (periodic g) p).trans (by rw [hg]; simp)
    · exact (h₂ p).symm
  rw [LinearMap.comp_apply,he]

/-- Genuine inverse curl on the smooth comparison family. -/
def K (m : ℕ) : Vorticity m →L[ℝ] strong m :=
  ((ambient m).comp (RealBiotSavart.sameOrder m)).restrict (by
    intro w hw
    obtain ⟨g,_,_,rfl⟩ := (mem_vorticity_iff m w).mp hw
    rw [ContinuousLinearMap.comp_apply,RealBiotSavart.sameOrder_ofSmooth,
      RealSmoothSobolev.ambient_ofSmooth]
    exact (mem_strong_iff _ _).mpr ⟨RealBiotSavart.smoothOperator g,
      RealCurl.physicalBiot_divergence g (smooth g) (periodic g),
      RealCurl.physicalBiot_mean_zero g (smooth g) (periodic g),rfl⟩)

theorem onto (m : ℕ) : Function.Surjective (K m) := by
  rintro ⟨u,hu⟩
  obtain ⟨v,hv,hm,rfl⟩ := (mem_strong_iff m u).mp hu
  refine ⟨⟨ofSmooth m (RealCurl.smoothOperator v),v,rfl⟩,Subtype.ext ?_⟩
  change ambient m (RealBiotSavart.sameOrder m (ofSmooth m (RealCurl.smoothOperator v))) = _
  rw [RealBiotSavart.sameOrder_ofSmooth,SmoothVelocityHodge.biot_curl v hv hm,
    RealSmoothSobolev.ambient_ofSmooth]

/-- Physical velocity and curl scale differently. In the actual
comparison the scalar is ω(x/(2π)), with no extra amplitude. -/
theorem physical_curl (v : SmoothField) (p : Plane) :
    planarCurl (PeriodGeometry.rescale period_pos v) p =
      planarCurl v (period⁻¹ • p) := by
  unfold planarCurl PhysicalStress.directional
  change fderiv ℝ (fun x => period * ((v : Plane → Plane) (period⁻¹ • x)).2) p (1,0) -
    fderiv ℝ (fun x => period * ((v : Plane → Plane) (period⁻¹ • x)).1) p (0,1) = _
  rw [PeriodDifferential.fderiv_scalar_scale_apply ((smooth v).snd.differentiable (by simp)),
    PeriodDifferential.fderiv_scalar_scale_apply ((smooth v).fst.differentiable (by simp)),
    mul_inv_cancel₀ period_pos.ne',one_mul,one_mul]

/-- Identification with the physical zero-mean inverse curl, including
the velocity rescaling on the period 2π torus. -/
theorem K_reconstructs (w : Vorticity m) (g : SmoothField)
    (hg : PhysicalMean.physicalMean g = 0) (he : ofSmooth m g = w.val) :
    ∃ v : SmoothField, realize m v = (K m w).val ∧ v ∈ solenoidalFields ∧
      PhysicalMean.physicalMean v = 0 ∧
      ∀ p, planarCurl (PeriodGeometry.rescale period_pos v) p =
        ((g : Plane → Plane) (period⁻¹ • p)).1 := by
  refine ⟨RealBiotSavart.smoothOperator g,?_,
    RealCurl.physicalBiot_divergence g (smooth g) (periodic g),
    RealCurl.physicalBiot_mean_zero g (smooth g) (periodic g),?_⟩
  · change _ = ambient m (RealBiotSavart.sameOrder m w.val)
    rw [← he,RealBiotSavart.sameOrder_ofSmooth,RealSmoothSobolev.ambient_ofSmooth]
  · intro p
    rw [physical_curl]
    exact (RealCurl.physicalBiot_curl g (smooth g) (periodic g) _).trans (by rw [hg]; simp)

def direction (m : ℕ) : Vorticity m →L[ℝ] phase m :=
  (ForcedSpace.direction m).comp (K m)

def variation (hle : r ≤ m) : Vorticity m →L[ℝ] variations r :=
  (inclusion hle).comp (K m)

theorem dense_variation (hle : r ≤ m) : DenseRange (variation hle) :=
  (inclusion_dense hle).comp (onto m).denseRange (inclusion hle).continuous

/-- The present and future means are computed from the *given* force. -/
def M (x : L2) (f : ℝ → L2) (t : ℝ) : Plane :=
  let c := mean x + ∫ s in (0:ℝ)..t, mean (f s)
  ((c 0).re,(c 1).re)

theorem continuous_mean (hT : 0 ≤ T) (hf : MemL2Hs m T f) :
    ContinuousOn (M x f) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn (fun t => mean (f t)) (uIcc 0 T) volume by
      rw [uIcc_of_le hT]; exact ForcedMean.integrable_mean hf)
  rw [uIcc_of_le hT] at h
  have hc : ContinuousOn (fun t => mean x + ∫ s in (0:ℝ)..t, mean (f s)) (Icc 0 T) :=
    continuousOn_const.add h
  exact (Complex.continuous_re.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn hc)).prodMk
      (Complex.continuous_re.comp_continuousOn ((continuous_apply 1).comp_continuousOn hc))

def constant (m : ℕ) : Plane →L[ℝ] phase m :=
  ((PhysicalMeanZeroDensity.constantRealization m).comp
    (period⁻¹ • ContinuousLinearMap.id ℝ Plane)).codRestrict _ (fun p =>
      (smoothStates m).le_topologicalClosure (realize_mem_smoothStates m _
        (AutonomousVorticityInvariants.constantField_divergence (period⁻¹ • p))))

theorem constant_value (m : ℕ) (p : Plane) :
    realization m (constant m p).val = toL2 (Momentum.constantField p) := by
  change realization m (realize m (constantField (period⁻¹ • p))) = _
  rw [PhysicalObservations.realization_realize,← PhysicalObservations.toL2_representativeField]
  congr 1
  ext1 q
  obtain ⟨y,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  change PeriodGeometry.quotient period_pos (PeriodGeometry.rescale period_pos
    (constantField (period⁻¹ • p))) (PeriodGeometry.toTorus period y) = p
  rw [PeriodGeometry.quotient_toTorus,PeriodGeometry.rescale_apply]
  exact smul_inv_smul₀ period_pos.ne' p

theorem constant_mean (u : L2) (hu : Velocity u)
    (h : mean u = mean x + ∫ s in (0:ℝ)..T, mean (f s)) :
    mean (toL2 (Momentum.constantField (M x f T))) = mean u := by
  funext i
  rw [Momentum.mean_toL2]
  simp only [Momentum.constantField_apply,integral_const,probReal_univ,one_smul,M,← h]
  fin_cases i <;> exact ForcedMean.real_mean hu.1 _

def family (m : ℕ) (x : L2) (f : ℝ → L2) (t : ℝ) (w : Vorticity m) : phase m :=
  constant m (M x f t) + direction m w

theorem comparison_velocity (m : ℕ) (x : L2) (f : ℝ → L2) (t : ℝ) (w : Vorticity m) :
    Velocity (realization m (family m x f t w).val) := by
  obtain ⟨v,hv,_,he⟩ := (mem_strong_iff m _).mp (K m w).property
  have he' : (family m x f t w).val =
      realize m (constantField (period⁻¹ • M x f t) + v) := by
    rw [map_add,he]
    rfl
  rw [he',PhysicalObservations.realization_realize]
  exact Planar.Periodic.physical_velocity (solenoidalFields.add_mem
    (AutonomousVorticityInvariants.constantField_divergence _) hv)

def comparison (m : ℕ) (x : L2) (f : ℝ → L2) (t : ℝ) :
    C(Vorticity m,PeriodicData.Energy) :=
  ⟨fun w => ⟨_,comparison_velocity m x f t w⟩,Continuous.subtype_mk
    ((realization m).continuous.comp (continuous_subtype_val.comp
      (continuous_const.add (direction m).continuous))) _⟩

theorem comparison_value (m : ℕ) (x : L2) (f : ℝ → L2) (t : ℝ) (w : Vorticity m) :
    (comparison m x f t w).val = toL2 (Momentum.constantField (M x f t)) +
      realization m (K m w).val := by
  change realization m (constant m (M x f t) + direction m w).val = _
  rw [Submodule.coe_add,map_add,constant_value]
  rfl

end Planar.Approximation.Periodic
