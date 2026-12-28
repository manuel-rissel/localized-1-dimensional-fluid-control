module
public import SingleControl.PressurePotential
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Velocity increments as a vector-valued time distribution -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

open scoped Distributions
variable {T : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℝ → E}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)

abbrev interval (T : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo (0:ℝ) T,isOpen_Ioo⟩
abbrev TimeTest (T : ℝ) := 𝓓(interval T, ℝ)

def testDeriv (T : ℝ) : TimeTest T →L[ℝ] TimeTest T :=
  TestFunction.lineDerivCLM ℝ (1:ℝ)

theorem deriv_apply (χ : TimeTest T) (t : ℝ) : testDeriv T χ t = deriv χ t := by
  rw [testDeriv,TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) (k := ⊤) χ (by simp)]
  rfl

omit [NormedSpace ℝ E] in
theorem local_time (hu : ∀ a : ℝ, 0 < a → MemLp u 2 (volume.restrict (Icc a T))) :
    LocallyIntegrableOn u (interval T) τ := by
  rw [locallyIntegrableOn_iff (interval T).isOpen.isLocallyClosed]
  intro k hk hc
  rcases k.eq_empty_or_nonempty with rfl|hne
  · exact integrableOn_empty
  obtain ⟨a,ha,hm⟩ := hc.exists_isMinOn hne (continuousOn_id (α := ℝ))
  have hh : k ⊆ Icc a T := fun t ht => ⟨hm ht,(hk ht).2.le⟩
  exact ((hu a (hk ha).1).integrable (by norm_num)).mono_measure
    ((Measure.restrict_mono hh (Measure.restrict_le_self (μ := volume) (s := Ioo 0 T))))

def regular (T : ℝ) (u : ℝ → E) : TimeTest T →L[ℝ] E :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) (volume.restrict (Ioo (0:ℝ) T)) u

theorem regular_apply (hu : LocallyIntegrableOn u (interval T) τ) (χ : TimeTest T) :
    regular T u χ = ∫ t in Ioo 0 T, χ t • u t :=
  TestFunction.integralAgainstBilinCLM_eq_integral hu

end SingleControl.Pressure

