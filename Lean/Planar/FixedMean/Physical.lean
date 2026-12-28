module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Approximation.TorusTargets
public import Planar.FiniteControls.Terminal

/-! # Removing the prescribed physical mean

The phase uses unit coordinates. Its mean is taken after returning to the
physical torus, and the constant field is pulled back with the inverse
velocity scaling. This retains the normalization in (2.6).
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (strong realization mem_strong_iff
  realization_realize toL2_representativeField)
open Planar.Approximation.Periodic (M constant constant_value continuous_mean)
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1100000

abbrev Phase := ↥(ForcedEvolution.phase 1)

variable {x : L2} {T : ℝ} {f : ℝ → L2}

/-- Real velocity coordinates of a physical Fourier coefficient. -/
def realPart : (Fin 2 → ℂ) →L[ℝ] Plane :=
  (Complex.reCLM.comp (ContinuousLinearMap.proj (0 : Fin 2))).prod
    (Complex.reCLM.comp (ContinuousLinearMap.proj (1 : Fin 2)))

theorem realPart_apply (c : Fin 2 → ℂ) : realPart c = ((c 0).re,(c 1).re) := rfl

/-- The mean velocity in physical units, on the full solenoidal phase. -/
def average : Phase →L[ℝ] Plane :=
  realPart.comp (ForcedMean.meanCLM.comp ((realization 1).comp (ForcedEvolution.phase 1).subtypeL))

theorem average_apply (u : Phase) :
    average u = realPart (mean (realization 1 u.val)) := by
  rw [← ForcedMean.meanCLM_apply]
  rfl

theorem average_constant (p : Plane) : average (constant 1 p) = p := by
  rw [average_apply,constant_value,realPart_apply,Momentum.mean_toL2,Momentum.mean_toL2]
  simp only [Momentum.constantField_apply,integral_const,probReal_univ,one_smul]
  simp [component]

/-- Projection onto the velocities whose physical mean vanishes. -/
def erase : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.id ℝ Phase - (constant 1).comp average

theorem erase_apply (u : Phase) : erase u = u - constant 1 (average u) := rfl

theorem erase_physical (u : Phase) :
    realization 1 (erase u).val =
      realization 1 u.val - toL2 (Momentum.constantField (average u)) := by
  rw [erase_apply,Submodule.coe_sub,map_sub,constant_value]

theorem average_erase (u : Phase) : average (erase u) = 0 := by
  rw [erase_apply,average.map_sub,average_constant,sub_self]

theorem erase_idem (u : Phase) : erase (erase u) = erase u := by
  rw [erase_apply (erase u),average_erase,map_zero,sub_zero]

theorem erase_constant (p : Plane) : erase (constant 1 p) = 0 := by
  rw [erase_apply,average_constant,sub_self]

theorem erase_eq_self_iff (u : Phase) : erase u = u ↔ average u = 0 := by
  constructor
  · intro h
    exact (congrArg average h).symm.trans (average_erase _)
  · intro h
    rw [erase_apply,h,map_zero,sub_zero]

theorem erase_direction (d : strong 1) :
    erase (ForcedSpace.direction 1 d) = ForcedSpace.direction 1 d := by
  apply (erase_eq_self_iff _).mpr
  rw [average_apply]
  change realPart (mean (realization 1 d.val)) = 0
  obtain ⟨v,_,hm,he⟩ := (mem_strong_iff 1 _).mp d.property
  rw [← he,realization_realize,← toL2_representativeField,
    FiniteControls.mean_representative hm,map_zero]

/-- The phase representative of the spatially constant vector M(t) in (2.6). -/
def meanPath (x : L2) (f : ℝ → L2) (t : ℝ) : Phase := constant 1 (M x f t)

theorem meanPath_physical (x : L2) (f : ℝ → L2) (t : ℝ) :
    realization 1 (meanPath x f t).val = toL2 (Momentum.constantField (M x f t)) :=
  constant_value 1 _

theorem average_meanPath (x : L2) (f : ℝ → L2) (t : ℝ) :
    average (meanPath x f t) = M x f t := average_constant _

theorem erase_meanPath (x : L2) (f : ℝ → L2) (t : ℝ) : erase (meanPath x f t) = 0 :=
  erase_constant _

theorem continuous_meanPath (x : L2) (hT : 0 ≤ T) (hf : MemL2Hs 0 T f) :
    ContinuousOn (meanPath x f) (Icc 0 T) :=
  (constant 1).continuous.comp_continuousOn (continuous_mean hT hf)

theorem restore_iff (x : L2) (f : ℝ → L2) (t : ℝ) (u : Phase) :
    erase u + meanPath x f t = u ↔ average u = M x f t := by
  constructor
  · intro h
    rw [← h,average.map_add,average_erase,zero_add,average_meanPath]
  · intro h
    rw [erase_apply,h,meanPath,sub_add_cancel]

theorem restore_of_mean (t : ℝ) (u : Phase)
    (h : mean (realization 1 u.val) = mean x + ∫ r in (0:ℝ)..t, mean (f r)) :
    erase u + meanPath x f t = u := by
  rw [restore_iff,average_apply,h]
  rfl

end Planar.FixedMean
