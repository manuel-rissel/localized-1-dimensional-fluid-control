module
public import SingleControl.TorusPointsRepair

/-! # A localized four-moment curl with prescribed Green observations -/
@[expose] public noncomputable section
namespace SingleControl.TorusPoints
open Set Filter MeasureTheory FlowAnalysis
open Periodization PeriodicVortices PuncturedLattice LocalTorusForcing
open GreenPotentialAnalytic PeriodicLogarithmicPotential GreenHessianSingularity
open scoped Topology ContDiff
local notation "ℙ" => ℝ × ℝ
variable {ι : Type} [Fintype ι] {x e : ι → ℙ} {O : Set ℙ}

open ZeroMeanTests GreenLerayProjection GlobalVectorCalculus LocalCoreTransport
open Planar.Interior
open RealSmoothSobolev (SmoothField smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open ControlFoundations.AdjointScalar (curl)
variable {w : ℙ → ℙ} {f g : ℙ → ℝ}

open LocalizedBoundary
open Planar.TorusCriterion (wrap wrap_mean wrap_sol)

def Realizes (O : Set ℙ) (x : ι → ℙ) (y : ι → ℙ) : Prop :=
  ∃ (U : SmoothField) (g : ℙ → ℝ), U ∈ solenoidalFields ∧ physicalMean U.val = 0 ∧
    IsTest O g ∧ (∀ p : Four, (∫ z, p.eval z * g z) = 0) ∧
    (curl U).val = periodize 1 g ∧ ∀ i, U.val (x i) = y i

theorem mean_scale (U : SmoothField) (c : ℝ) (h : physicalMean U.val = 0) :
    physicalMean (c • U).val = 0 := by
  change (∫ z in cell 1, c • U.val z) = 0
  rw [integral_smul]
  exact (congrArg (c • ·) h).trans (smul_zero c)

omit [Fintype ι] in
theorem corrected (ho : IsOpen O) (hn : O.Nonempty) (hs : O ⊆ (removed x)ᶜ)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hw' : tsupport w ⊆ O)
    (h₁ : (∫ y, (w y).1) = 0) (h₂ : (∫ y, (w y).2) = 0) :
    Realizes O x (fun i => projectedField w (x i)) := by
  obtain ⟨q,hq,_,hq'⟩ := exists_normalized_test ho hn
  let V : SmoothField := ⟨projectedField w,projectedField_contDiff w hw hc,
    projectedField_periodic w⟩
  have hv : V ∈ solenoidalFields := projectedField_divergence w hw hc
  have hm : physicalMean V.val = 0 :=
    (PhysicalMean.physicalMean_zero_iff 0 _ (smooth V) (periodic V)).mpr
      (projectedField_mean_zero_of_integrals_zero 0 w hw hc h₁ h₂)
  have ha : TwoDisk.Supported O (Extension.field q) :=
    ⟨Extension.field_smooth hq.1,hq.2.1.of_isClosed_subset (isClosed_tsupport _)
      (WallEvolution.field_support q),(WallEvolution.field_support q).trans hq.2.2,
      Extension.field_div hq.1⟩
  let W := wrap ha
  refine ⟨V - cost w • W,repair w q,solenoidalFields.sub_mem hv
    (solenoidalFields.smul_mem _ (wrap_sol ha)),?_,repair_test hw hc hw' hq,
    repair_zero hw hc h₁ h₂ hq hq',?_,?_⟩
  · exact (PhysicalMean.physicalMean_sub V.val (cost w • W).val (smooth _).continuous
      (smooth _).continuous).trans (by rw [hm,mean_scale _ _ (wrap_mean ha),sub_zero])
  · have hv' : (curl V).val = periodize 1 (planarCurl w) :=
      (planarCurl_eq_of_gradient_decomposition (periodizeVector_contDiff_of_compact
        one_pos hc hw) (projectionPotential_contDiff w hw hc) rfl).trans (periodic_curl hw hc)
    have hw'' : (curl W).val = periodize 1 (planarLap q) := by
      rw [Shifts.lap_eq q hq.1,← WallEvolution.field_curl]
      exact periodic_curl ha.smooth ha.compact
    rw [map_sub,map_smul]
    change (curl V).val - cost w • (curl W).val = _
    rw [hv',hw'']
    have hk : HasCompactSupport (planarLap q) := hq.2.1.of_isClosed_subset (isClosed_tsupport _) (planarLap_support q)
    have hj : HasCompactSupport (fun y => cost w • planarLap q y) := HasCompactSupport.smul_left (f := fun _ => cost w) hk
    exact (periodize_sub one_pos (compact_curl hc) hj).trans
      (by rw [periodize_smul_const]; rfl) |>.symm
  intro i
  have hz : W.val (x i) = 0 :=
    SeparatedControlRegion.periodizeVector_eq_zero_of_support_avoids_poles _ _
      fun _ hy => (avoid x).mp (hs (ha.inside hy)) i
  change V.val (x i) - cost w • W.val (x i) = V.val (x i)
  rw [hz,smul_zero,sub_zero]

end SingleControl.TorusPoints

