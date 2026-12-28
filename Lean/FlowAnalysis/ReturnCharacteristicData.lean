module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ProjectedReturnSobolev
public import FlowAnalysis.FundamentalParameter
public import FlowAnalysis.CharacteristicGeometry
public import FlowAnalysis.LinearizedReturn

@[expose] public section

/-!
# Actual coefficient data for the constructed return characteristics

The only geometric selection is the already proved finite visiting schedule
and its localized cutoff.  Its complete smooth flow, actual spatial velocity
derivative, fundamental operator, and positive characteristic denominator are
then constructed.  No flow, fundamental solution, or regularity of an output
characteristic field is assumed.
-/

noncomputable section

namespace FlowAnalysis.ReturnCharacteristicData

open Set Periodization LocalTorusForcing TorusFourier SmoothFlowWords
open ProjectedReturnTrajectory CharacteristicControl EulerianCharacteristic

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

/-- The finite words and cutoff are supplied by the unconditional geometric
existence theorem; all subsequent ODE data are definitions from this choice. -/
structure Data (ω : Set Torus) where
  χ : C(Torus, ℝ)
  χ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (toTorus p))
  χ_support : tsupport χ ⊆ ω
  χ_range : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1
  words : List (Word (ω := ω))
  δ : ℝ
  δ_pos : 0 < δ
  visiting : ∀ p, δ ≤ VisitingWeight.weight
    (trajectory (VisitingLoops.concatenateLoops words))
    (visitingWindow (VisitingLoops.concatenateLoops words)) (fun x => χ (toTorus x)) p

theorem nonempty_data (hω : IsOpen ω) (hne : ω.Nonempty) : Nonempty (Data ω) := by
  obtain ⟨χ, hs, hsup, hr, words, δ, hδ, _, _, hv⟩ :=
    exists_smooth_planar_return_schedule hω hne
  exact ⟨⟨χ, hs, hsup, hr, words, δ, hδ, hv⟩⟩

def of_open (hω : IsOpen ω) (hne : ω.Nonempty) : Data ω :=
  Classical.choice (nonempty_data hω hne)

def Data.word (d : Data ω) : Word (ω := ω) := VisitingLoops.concatenateLoops d.words

def flow (d : Data ω) (t : ℝ) : Plane ≃ Plane := (trajectoryHomeomorph d.word t).toEquiv

def U (d : Data ω) (t : ℝ) (x : Plane) : Plane := velocity d.word t x

theorem flow_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => flow d p.1 p.2) :=
  trajectory_contDiff d.word

theorem inverse_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => (flow d p.1).symm p.2) :=
  trajectory_inverse_contDiff d.word

theorem flow_initial (d : Data ω) : flow d 0 = Equiv.refl Plane := by
  apply Equiv.ext
  exact trajectory_initial d.word

theorem flow_final (d : Data ω) : flow d 1 = Equiv.refl Plane := by
  apply Equiv.ext
  exact trajectory_return_final d.words

theorem flow_hasDerivAt (d : Data ω) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => flow d s x) (U d t (flow d t x)) t :=
  trajectory_hasDerivAt d.word t x

theorem flow_shift (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    flow d t (x + shift 1 k) = flow d t x + shift 1 k :=
  trajectory_shift d.word t x k

theorem inverse_shift (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    (flow d t).symm (x + shift 1 k) = (flow d t).symm x + shift 1 k :=
  ProjectedReturnVolume.trajectory_inverse_shift d.word t x k

theorem U_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => U d p.1 p.2) :=
  velocity_contDiff d.word

theorem U_slice_contDiff (d : Data ω) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (U d t) :=
  (U_contDiff d).comp (contDiff_const.prodMk contDiff_id)

theorem wordVelocity_periodic (w : Word (ω := ω)) (a t : ℝ) (x : Plane) (k : Lattice) :
    wordVelocity LocalizedProjectedSpanning.velocity w a t (x + shift 1 k) =
      wordVelocity LocalizedProjectedSpanning.velocity w a t x := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    simp only [wordVelocity, LocalizedProjectedSpanning.velocity_periodic, ih]

theorem U_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    U d t (x + shift 1 k) = U d t x := by
  simp only [U, velocity, unitVelocity, wordVelocity_periodic]

theorem wordVelocity_divergence (w : Word (ω := ω)) (a t : ℝ) (x : Plane) :
    PhysicalStress.divergence (wordVelocity LocalizedProjectedSpanning.velocity w a t) x = 0 := by
  induction w generalizing a with
  | nil => simp [wordVelocity, PhysicalStress.divergence, PhysicalStress.directional]
  | cons b w ih =>
    let hs := LocalizedProjectedSpanning.velocity_contDiff b.1.1
    have hw : ContDiff ℝ (⊤ : ℕ∞)
        (wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t) :=
      (wordVelocity_contDiff LocalizedProjectedSpanning.velocity
        LocalizedProjectedSpanning.velocity_contDiff w (a + 1)).comp
        (contDiff_const.prodMk contDiff_id)
    change PhysicalStress.divergence (fun y =>
      letterCoefficient b a t • LocalizedProjectedSpanning.velocity b.1.1 y +
      wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t y) x = 0
    rw [LinearizedReturn.physical_divergence_add (contDiff_const.fun_smul hs) hw,
      PeriodicCoreField.divergence_const_smul hs,
      LocalizedProjectedSpanning.velocity_divergence, ih, mul_zero, add_zero]

theorem U_divergence (d : Data ω) (t : ℝ) (x : Plane) :
    PhysicalStress.divergence (U d t) x = 0 := by
  have hw : ContDiff ℝ (⊤ : ℕ∞)
      (wordVelocity LocalizedProjectedSpanning.velocity d.word 0 (duration d.word * t)) :=
    (wordVelocity_contDiff LocalizedProjectedSpanning.velocity
      LocalizedProjectedSpanning.velocity_contDiff d.word 0).comp
      (contDiff_const.prodMk contDiff_id)
  change PhysicalStress.divergence (fun y => duration d.word •
    wordVelocity LocalizedProjectedSpanning.velocity d.word 0 (duration d.word * t) y) x = 0
  rw [PeriodicCoreField.divergence_const_smul hw, wordVelocity_divergence, mul_zero]

theorem U_tsupport_subset (d : Data ω) : tsupport (U d) ⊆ Ioo (0 : ℝ) 1 :=
  velocity_tsupport_subset d.word

/-- The actual spatial Jacobian, obtained by restricting the joint derivative. -/
def matrix (d : Data ω) (t : ℝ) (x : Plane) : Plane →L[ℝ] Plane :=
  (fderiv ℝ (fun p : ℝ × Plane => U d p.1 p.2) (t, x)).comp
    (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem matrix_eq_fderiv (d : Data ω) (t : ℝ) (x : Plane) :
    matrix d t x = fderiv ℝ (U d t) x := by
  have h := ((U_contDiff d).differentiable (by simp) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  exact h.fderiv.symm

theorem matrix_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => matrix d p.1 p.2) :=
  ((U_contDiff d).fderiv_right (by simp)).clm_comp contDiff_const

theorem matrix_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    matrix d t (x + shift 1 k) = matrix d t x := by
  simp only [matrix_eq_fderiv]
  exact PeriodicForwardFlow.fderiv_periodic (U d t) (U_periodic d t) x k

def alongCoefficient (d : Data ω) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  matrix d p.1 (flow d p.1 p.2)

theorem alongCoefficient_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (alongCoefficient d) :=
  (matrix_contDiff d).comp (contDiff_fst.prodMk (flow_contDiff d))

theorem alongCoefficient_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    alongCoefficient d (t, x + shift 1 k) = alongCoefficient d (t, x) := by
  simp only [alongCoefficient, flow_shift, matrix_periodic]

def fundamental (d : Data ω) (x : Plane) (t : ℝ) : Plane ≃L[ℝ] Plane :=
  FundamentalParameter.family (alongCoefficient d) (alongCoefficient_contDiff d).continuous x t

theorem fundamental_initial (d : Data ω) (x : Plane) :
    fundamental d x 0 = ContinuousLinearEquiv.refl ℝ Plane :=
  FundamentalParameter.family_initial _ _ x

theorem fundamental_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Plane => (fundamental d p.2 p.1 : Plane →L[ℝ] Plane)) :=
  FundamentalParameter.family_joint_contDiff _ (alongCoefficient_contDiff d)

theorem fundamental_inverse_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Plane => ((fundamental d p.2 p.1).symm : Plane →L[ℝ] Plane)) :=
  FundamentalParameter.family_symm_joint_contDiff _ (alongCoefficient_contDiff d)

theorem fundamental_hasDerivAt (d : Data ω) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => (fundamental d x s : Plane →L[ℝ] Plane))
      (-(matrix d t (flow d t x)).comp (fundamental d x t : Plane →L[ℝ] Plane)) t := by
  simpa only [fundamental, alongCoefficient, ContinuousLinearMap.neg_comp] using
    FundamentalParameter.family_hasDerivAt (alongCoefficient d)
      (alongCoefficient_contDiff d).continuous x t

theorem fundamental_periodic (d : Data ω) (x : Plane) (t : ℝ) (k : Lattice) :
    fundamental d (x + shift 1 k) t = fundamental d x t := by
  apply ContinuousLinearEquiv.coe_injective
  change FundamentalOperator.forward (fun s => alongCoefficient d (s, x + shift 1 k)) t =
    FundamentalOperator.forward (fun s => alongCoefficient d (s, x)) t
  simp only [alongCoefficient_periodic]

def cutoff (d : Data ω) (t : ℝ) (x : Plane) : ℝ :=
  visitingWindow d.word t * d.χ (toTorus x)

theorem cutoff_contDiff (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Plane => cutoff d p.1 p.2) :=
  ((visitingWindow_contDiff d.word).comp contDiff_fst).mul (d.χ_smooth.comp contDiff_snd)

theorem cutoff_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    cutoff d t (x + shift 1 k) = cutoff d t x := by
  simp only [cutoff, toTorus_shift]

theorem cutoff_nonneg (d : Data ω) (t : ℝ) (x : Plane) : 0 ≤ cutoff d t x :=
  mul_nonneg (visitingWindow_nonneg d.word t) (d.χ_range _).1

theorem denominator_eq_weight (d : Data ω) (x : Plane) :
    cumulativeWeight (trajectoryCutoff (flow d) (cutoff d) x) 1 =
      VisitingWeight.weight (trajectory d.word) (visitingWindow d.word)
        (fun y => d.χ (toTorus y)) x := rfl

theorem denominator_pos (d : Data ω) (x : Plane) :
    0 < cumulativeWeight (trajectoryCutoff (flow d) (cutoff d) x) 1 := by
  rw [denominator_eq_weight]
  exact d.δ_pos.trans_le (d.visiting x)

theorem denominator_ne_zero (d : Data ω) (x : Plane) :
    cumulativeWeight (trajectoryCutoff (flow d) (cutoff d) x) 1 ≠ 0 :=
  ne_of_gt (denominator_pos d x)

theorem cutoff_spatial_tsupport (d : Data ω) (t : ℝ) :
    tsupport (cutoff d t) ⊆ toTorus ⁻¹' tsupport d.χ := by
  apply closure_minimal _ ((isClosed_tsupport d.χ).preimage toTorus_continuous)
  intro x hx
  apply subset_tsupport
  intro hz
  exact hx (by simp only [cutoff, hz, mul_zero])

theorem cutoff_time_tsupport (d : Data ω) :
    tsupport (cutoff d) ⊆ tsupport (visitingWindow d.word) := by
  apply closure_mono
  intro t ht hz
  apply ht
  funext x
  simp only [cutoff, hz, zero_mul, Pi.zero_apply]

theorem cutoff_time_tsupport_subset (d : Data ω) :
    tsupport (cutoff d) ⊆ Ioo (0 : ℝ) 1 :=
  (cutoff_time_tsupport d).trans (visitingWindow_tsupport_subset d.word)

theorem cutoff_joint_tsupport (d : Data ω) :
    tsupport (fun p : ℝ × Plane => cutoff d p.1 p.2) ⊆
      tsupport (visitingWindow d.word) ×ˢ (toTorus ⁻¹' tsupport d.χ) := by
  apply closure_minimal _
    ((isClosed_tsupport (visitingWindow d.word)).prod
      ((isClosed_tsupport d.χ).preimage toTorus_continuous))
  intro p hp
  constructor
  · apply subset_tsupport
    intro hz
    exact hp (by simp only [cutoff, hz, zero_mul])
  · apply subset_tsupport
    intro hz
    exact hp (by simp only [cutoff, hz, mul_zero])

end FlowAnalysis.ReturnCharacteristicData
