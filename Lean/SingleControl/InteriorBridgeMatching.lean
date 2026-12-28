module
public import SingleControl.InteriorBridgeFamily
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Exact finite observations under the test-vorticity hypothesis -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Approximation Planar.Approximation.Bounded
open Planar.WallData Planar.FreeControl Planar.Interior.Multiple
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Wall dom}
  {ι Q : Type} [Fintype ι] [MetricSpace Q] {P : Profiles c ι}
  {ν T a b ε : ℝ} {F : ℝ → H Ω} {x : Solenoidal Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

/-- The same family is continuous in the strong endpoint topology. -/
theorem write_dense (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Hypothesis P ν T x F) : DenseFamilies (attainable P ν T x F) := by
  intro K _ _ v ε hε
  obtain ⟨b,hb,a,ha,α,hα,y,hr,he⟩ := write_family hν hT hf hu v hε
  refine ⟨y,fun p => ⟨a,⟨ha.1,ha.2.trans hb.2⟩,α p,
    (hα.extend ha.1 hb.2).admissible ha.1 hb.2 p,
    fun i => (hα.support p i).trans (Icc_subset_Icc_right hb.2.le),hr p⟩,fun p => ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp
    (lt_of_le_of_lt (le_iSup (fun q => ENNReal.ofReal ‖y q - v q‖) p) he)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a local observation, the selected endpoint must belong to its domain. -/
theorem nonlinear_near {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A U : Set Y} (ha : DenseFamilies A) {v : Y}
    (hU : U ∈ 𝓝 v) {G : Y → E} (hG : ContDiffOn ℝ 1 G U)
    (hs : Function.Surjective (fderiv ℝ G v)) (hε : 0 < ε) :
    ∃ y ∈ A, y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v := by
  have hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y :=
    (eventually_mem_nhds_iff.mpr hU).mono fun _ h => hG.continuousOn.continuousAt h
  have hd := (hG.differentiableOn_one.differentiableAt hU).hasFDerivAt
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y,hy,he,hgy⟩ := nonlinear_match ha hc hd hs (lt_min hε hr)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  exact ⟨y,hy,hb (Metric.mem_ball.mpr (by rwa [dist_eq_norm])),he₁,hgy⟩

/-- Proposition 3.3 for arbitrary finite families of volume and wall profiles.
The linear case is Planar.Approximation.Bounded.proposition_3_3. -/
theorem write_nonlinear (hν : 0 < ν) (hT : 0 < T) (hf : MemLp F 2 τ)
    (hu : Hypothesis P ν T x F) {U : Set (X Ω)} {v : X Ω} (hU : U ∈ 𝓝 v)
    {G : X Ω → E} (hG : ContDiffOn ℝ 1 G U) (hs : Function.Surjective (fderiv ℝ G v))
    (hε : 0 < ε) :
    ∃ y ∈ attainable P ν T x F, y ∈ U ∧ ‖y - v‖ < ε ∧ G y = G v :=
  nonlinear_near (write_dense hν hT hf hu) hU hG hs hε

end SingleControl.InteriorBridge
