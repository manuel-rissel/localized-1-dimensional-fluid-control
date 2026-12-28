module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.ReturnCharacteristicBackground
public import FlowAnalysis.CanonicalLinearizedProjection

@[expose] public section

/-!
# The actual localized source of the constructed return background

The source is the same finite smooth schedule as the return velocity,
applied to the genuine localized inputs before their Leray projection.
Finite-word induction proves that projecting this actual source gives
the actual return velocity.  The canonical physical potential therefore
provides an actual smooth periodic gradient decomposition.
-/

noncomputable section

namespace FlowAnalysis.ReturnBackgroundSource

open Set Periodization LocalTorusForcing TorusFourier TorusSobolev CoreTransportSobolev
open SmoothFlowWords ProjectedReturnTrajectory ReturnCharacteristicData
open ReturnCharacteristicBackground MixedLinearity GlobalBackgroundEvolution

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

theorem inputWord_smooth (w : Word (ω := ω)) (a t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (wordVelocity LocalizedProjectedSpanning.input w a t) :=
  (wordVelocity_contDiff LocalizedProjectedSpanning.input
    LocalizedProjectedSpanning.input_contDiff w a).comp
      (contDiff_const.prodMk contDiff_id)

theorem inputWord_periodic (w : Word (ω := ω)) (a t : ℝ) (x : Plane) (k : Lattice) :
    wordVelocity LocalizedProjectedSpanning.input w a t (x + shift 1 k) =
      wordVelocity LocalizedProjectedSpanning.input w a t x := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => simp only [wordVelocity, LocalizedProjectedSpanning.input_periodic, ih]

theorem inputWord_projection (m : ℕ) (w : Word (ω := ω)) (a t : ℝ) :
    projection (m : ℝ) (planarSobolev m (wordVelocity LocalizedProjectedSpanning.input w a t)
      (inputWord_smooth w a t) (inputWord_periodic w a t)) =
      planarSobolev m (wordVelocity LocalizedProjectedSpanning.velocity w a t)
        (wordVelocity_smooth w a t) (wordVelocity_periodic w a t) := by
  induction w generalizing a with
  | nil =>
    change projection (m : ℝ)
      (planarSobolev m (fun _ : Plane => (0 : Plane)) _ _) =
        planarSobolev m (fun _ : Plane => (0 : Plane)) _ _
    rw [planarSobolev_zero, map_zero]
  | cons b w ih =>
    let hi := LocalizedProjectedSpanning.input_contDiff b.1.1
    let hv := LocalizedProjectedSpanning.velocity_contDiff b.1.1
    change ((projection (m : ℝ)).restrictScalars ℝ)
      (planarSobolev m (fun x => letterCoefficient b a t •
        LocalizedProjectedSpanning.input b.1.1 x +
          wordVelocity LocalizedProjectedSpanning.input w (a + 1) t x) _ _) =
      planarSobolev m (fun x => letterCoefficient b a t •
        LocalizedProjectedSpanning.velocity b.1.1 x +
          wordVelocity LocalizedProjectedSpanning.velocity w (a + 1) t x) _ _
    rw [planarSobolev_add m _ _ (contDiff_const.fun_smul hi) (inputWord_smooth w (a + 1) t)
      (fun x k => congrArg (fun y : Plane => letterCoefficient b a t • y)
        (LocalizedProjectedSpanning.input_periodic b.1.1 x k)) (inputWord_periodic w (a + 1) t),
      planarSobolev_add m _ _ (contDiff_const.fun_smul hv) (wordVelocity_smooth w (a + 1) t)
      (fun x k => congrArg (fun y : Plane => letterCoefficient b a t • y)
        (LocalizedProjectedSpanning.velocity_periodic b.1.1 x k))
      (wordVelocity_periodic w (a + 1) t),
      planarSobolev_smul, planarSobolev_smul, map_add, map_smul]
    change letterCoefficient b a t • projection (m : ℝ)
      (LocalizedProjectedSpanning.inputSobolev m b.1.1) +
      projection (m : ℝ) (planarSobolev m (wordVelocity LocalizedProjectedSpanning.input w (a + 1) t)
        (inputWord_smooth w (a + 1) t) (inputWord_periodic w (a + 1) t)) =
      letterCoefficient b a t • LocalizedProjectedSpanning.velocitySobolev m b.1.1 + _
    rw [LocalizedProjectedSpanning.projection_input, ih]

def source (d : Data ω) : ℝ → Plane → Plane :=
  unitVelocity LocalizedProjectedSpanning.input d.word

theorem source_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (source d)) :=
  unitVelocity_contDiff LocalizedProjectedSpanning.input
    LocalizedProjectedSpanning.input_contDiff d.word

theorem source_slice_smooth (d : Data ω) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (source d t) := slice_contDiff _ (source_smooth d) t

theorem source_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    source d t (x + shift 1 k) = source d t x := by
  simp only [source, unitVelocity, inputWord_periodic]

theorem source_projection (d : Data ω) (m : ℕ) (t : ℝ) :
    projection (m : ℝ) (planarSobolev m (source d t)
      (source_slice_smooth d t) (source_periodic d t)) =
      planarSobolev m (U d t) (U_slice_contDiff d t) (U_periodic d t) := by
  change ((projection (m : ℝ)).restrictScalars ℝ)
    (planarSobolev m (fun x => duration d.word •
      wordVelocity LocalizedProjectedSpanning.input d.word 0 (duration d.word * t) x) _ _) =
    planarSobolev m (fun x => duration d.word •
      wordVelocity LocalizedProjectedSpanning.velocity d.word 0 (duration d.word * t) x) _ _
  rw [planarSobolev_smul m _ (inputWord_smooth d.word 0 (duration d.word * t))
      (inputWord_periodic d.word 0 (duration d.word * t)),
    planarSobolev_smul m _ (wordVelocity_smooth d.word 0 (duration d.word * t))
      (wordVelocity_periodic d.word 0 (duration d.word * t)), map_smul]
  exact congrArg (fun v : Sobolev (m : ℝ) => duration d.word • v)
    (inputWord_projection m d.word 0 (duration d.word * t))

theorem source_mean_zero (d : Data ω) (m : ℕ) (t : ℝ) :
    mean (planarSobolev m (source d t) (source_slice_smooth d t) (source_periodic d t)).1 = 0 := by
  rw [← projection_mean, source_projection, U_mean_zero]

def sourceFamily (d : Data ω) : CanonicalLinearizedProjection.Family where
  value := source d
  smooth := source_smooth d
  periodic := source_periodic d

def potential (d : Data ω) : ℝ → Plane → ℝ :=
  CanonicalLinearizedProjection.potential (sourceFamily d)

theorem potential_smooth (d : Data ω) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (potential d t) :=
  CanonicalLinearizedProjection.potential_smooth (sourceFamily d) t

theorem potential_joint_smooth (d : Data ω) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (potential d)) :=
  CanonicalLinearizedProjection.potential_joint_smooth (sourceFamily d)

theorem potential_periodic (d : Data ω) (t : ℝ) (x : Plane) (k : Lattice) :
    potential d t (x + shift 1 k) = potential d t x :=
  CanonicalLinearizedProjection.potential_periodic (sourceFamily d) t x k

theorem U_eq_canonical_state (d : Data ω) (t : ℝ) :
    U d t = CanonicalLinearizedProjection.state (sourceFamily d) t := by
  apply CanonicalLinearizedProjection.physical_eq_of_planarSobolev_eq 0 _ _
    (U_slice_contDiff d t) (CanonicalLinearizedProjection.state_smooth (sourceFamily d) t)
    (U_periodic d t) (CanonicalLinearizedProjection.state_periodic (sourceFamily d) t)
  rw [CanonicalLinearizedProjection.state_sobolev]
  exact (source_projection d 0 t).symm

theorem U_decomposition (d : Data ω) (t : ℝ) :
    U d t = fun x => source d t x + PeriodicStationarity.planarGradient (potential d t) x := by
  rw [U_eq_canonical_state]
  rfl

theorem inputWord_tsupport (w : Word (ω := ω)) (a t : ℝ) :
    tsupport (wordVelocity LocalizedProjectedSpanning.input w a t) ⊆
      toTorus ⁻¹' wordRegion w := by
  induction w generalizing a with
  | nil => simp [wordVelocity, tsupport, Function.support]
  | cons b w ih =>
    apply closure_minimal _ ((wordRegion_closed (b :: w)).preimage toTorus_continuous)
    intro x hx
    by_contra hn
    have h₁ : LocalizedProjectedSpanning.input b.1.1 x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hn (Or.inl (input_tsupport_subset_sourceRegion b.1.1 h)))
    have h₂ : wordVelocity LocalizedProjectedSpanning.input w (a + 1) t x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr (ih (a + 1) h)))
    exact hx (by simp only [wordVelocity, h₁, h₂, smul_zero, add_zero])

theorem source_tsupport (d : Data ω) (t : ℝ) :
    tsupport (source d t) ⊆ toTorus ⁻¹' backgroundRegion d :=
  (tsupport_smul_subset_right (fun _ : Plane => duration d.word)
    (wordVelocity LocalizedProjectedSpanning.input d.word 0 (duration d.word * t))).trans
      (inputWord_tsupport d.word 0 (duration d.word * t))

theorem source_time_tsupport (d : Data ω) : tsupport (source d) ⊆ Ioo (0 : ℝ) 1 :=
  unitVelocity_tsupport_subset LocalizedProjectedSpanning.input d.word

def sourceSpace (d : Data ω) : Submodule ℝ (Plane → Plane) :=
  controlSpace LocalizedProjectedSpanning.input d.word

theorem sourceSpace_finiteDimensional (d : Data ω) : FiniteDimensional ℝ (sourceSpace d) :=
  controlSpace_finiteDimensional LocalizedProjectedSpanning.input d.word

theorem source_mem_sourceSpace (d : Data ω) (t : ℝ) : source d t ∈ sourceSpace d :=
  unitVelocity_mem_controlSpace LocalizedProjectedSpanning.input d.word t

end FlowAnalysis.ReturnBackgroundSource
