module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PhysicalEnergyControl
public import ControlFoundations.SmoothObservables

/-!
# One fixed localized force on the two-dimensional torus

The profile is the sum of the two physical fields. The reduction
from short-time availability of local projected sources to the terminal
assertion is separated here from its proof in ScalarForcing.Main.
-/
@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalActuatorCoefficients PhysicalObservations ForcedEvolution ForcedSpace
open Registry Families

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1200000

/-- A single scalar control, supported in any prescribed final window. -/
def Controls (W : C(Torus, Registry.Plane)) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
    mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
      tsupport α ⊆ Ioo (T-δ) T ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
        Terminal r ε E (u T) y

/-- The physical profile has the claimed regularity and is the actual sum A + F. -/
def IsProfile (ω : Set Torus) (W : C(Torus, Registry.Plane)) : Prop :=
  IsSmooth W ∧ tsupport W ⊆ ω ∧ HasCompactSupport W ∧
    (∀ x, Registry.divergence (Registry.lift W) x = 0) ∧
    (∫ q, W q ∂haar) = 0 ∧ toL2 W ≠ 0 ∧
    ∃ g : Fin 2 → C(Torus, Registry.Plane), ActuatorFormula.IsPair ω g ∧
      W = g 0 + g 1

def Statement (ω : Set Torus) : Prop :=
  ∃ W : C(Torus, Registry.Plane), IsProfile ω W ∧ Controls W

/-- The two columns are identical so that existing evolution operators
can be used. Their total force is exactly that of one scalar, as proved below. -/
def repeated (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) : Fin 2 → SmoothField :=
  fun _ => Localized.pair z ha 0 + Localized.pair z ha 1

def field (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) : C(Torus, Registry.Plane) :=
  representativeField (repeated z ha 0)

theorem sum_field (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) :
    field z ha = representativeField (Localized.pair z ha 0) +
      representativeField (Localized.pair z ha 1) := by
  ext1 q
  obtain ⟨x,rfl⟩ := PeriodGeometry.toTorus_surjective period q
  simp only [field,repeated,representativeField,ContinuousMap.add_apply,
    PeriodGeometry.quotient_toTorus,map_add]
  rfl

theorem sum_ne_zero (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (hs : a < 1/10) :
    toL2 (field z ha) ≠ 0 := by
  let v := fun i => toL2 (representativeField (Localized.pair z ha i))
  have hi : LinearIndependent ℝ v := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Fintype.card_fin]
    exact (DirectCorrection.representative_dimension (Localized.pair z ha)
      (Localized.pair_dimension z ha hs)).symm
  rw [sum_field, SmoothObservables.toL2_add]
  intro h
  change v 0 + v 1 = 0 at h
  apply (linearIndependent_fin2.mp hi).2 (-1)
  rw [neg_one_smul]
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem repeated_solenoidal (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (i : Fin 2) :
    repeated z ha i ∈ solenoidalFields :=
  solenoidalFields.add_mem (Localized.pair_divergence z ha 0) (Localized.pair_divergence z ha 1)

theorem repeated_profiles {ω : Set Torus} (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hl : ControlRegionGeometry.localizationSet z a ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) :
    Registry.Profiles ω (fun _ => field z ha) := by
  have hspan (i : Fin 2) : repeated z ha i ∈ physicalSpan (Localized.pair z ha) :=
    (physicalSpan _).add_mem (Submodule.subset_span (mem_range_self 0))
      (Submodule.subset_span (mem_range_self 1))
  apply PulseFamilies.profiles_of_pair (ω := ω) (repeated z ha) _
    (repeated_solenoidal z ha) (fun i => Localized.pair_span_mean z ha _ (hspan i))
  intro i
  apply Subset.trans _ hl
  apply closure_minimal _ (ControlRegionGeometry.localizationSet_closed z a)
  intro q hq
  by_contra hn
  obtain ⟨p,rfl⟩ := LocalTorusForcing.toTorus_surjective q
  exact hq (Localized.pair_span_outside z ha _ (hspan i) p hn)

theorem profile {ω : Set Torus} (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (hs : 10*a < 1) (hl : ControlRegionGeometry.localizationSet z a ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) : IsProfile ω (field z ha) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := repeated_profiles z ha hl
  exact ⟨h₁ 0,h₂ 0,h₃ 0,h₄ 0,h₅ 0,sum_ne_zero z ha (by linarith),
    _,ActuatorFormula.physical_pair z ha hs hl,sum_field z ha⟩

/-- Unconditional construction of the localized nonzero sum for every region. -/
theorem exists_profile {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W, IsProfile ω W := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hnonempty : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨q,hq⟩ := hne
    exact ⟨σ.symm q,by simpa only [mem_preimage,σ.apply_symm_apply] using hq⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hnonempty
  exact ⟨field z ha,profile z ha hs hl⟩

theorem collapse (W : C(Torus, Registry.Plane)) (f : ℝ → L2) (c : Fin 2 → ℝ → ℝ) :
    totalForce f (fun _ => W) c =
      (fun t => f t + (c 0 + c 1) t • toL2 W) := by
  funext t
  simp only [totalForce,forcing,Fin.sum_univ_two,Pi.add_apply,add_smul]

/-- A nonempty open set supports arbitrary local projected sources
of zero integral for the actual sum A+F. The ambient space includes
all continuous amplitudes on the compact parameter space. -/
def LocalRecovery : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (m : ℕ) (hm : 1 ≤ m) (ν T : ℝ) (hν : 0 < ν), 0 < T →
    ∀ (f : ℝ → L2) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : ForcedReach.FreeEndpoint m ν T f)
    (z : ℝ × ℝ) (a : ℝ) (ha : 0 < a), 10*a < 1 →
    ∃ O : Set TorusFourier.Torus, IsOpen O ∧ O.Nonempty ∧
      SmoothFamily.LocalForcingAvailable m
        (ambient (ForcedReach.evolution K (fun _ => field z ha) m ν T f he)
          (ForcedPulse.idle hm hν hf he (repeated z ha) (repeated_solenoidal z ha))) O

/-- Adjoint propagation turns local increments into arbitrary families. -/
theorem family (hloc : LocalRecovery)
    {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {m : ℕ} {ν T : ℝ} {f : ℝ → L2}
    (hm : 1 ≤ m) (hν : 0 < ν) (hT : 0 < T) (hf : ∃ F, ForceCost.Approx m T f F)
    (he : ForcedReach.FreeEndpoint m ν T f)
    (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (hs : 10*a < 1)
    (b : phase m) (V : C(K,strong m)) :
    (ForcedReach.evolution K (fun _ => field z ha) m ν T f he).Relates
      (ContinuousMap.const K b) (ContinuousMap.const K b +
        ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction m) V) := by
  let g := repeated z ha
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  let Q := ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))
  let e := ForcedReach.evolution K (fun _ => field z ha) m ν T f he
  have hg : ∀ i, g i ∈ solenoidalFields := repeated_solenoidal z ha
  have H : Model e hν' D Q := FullControl.model K hm hν hT hf he g hg D
  obtain ⟨O,hO,hne,hlocal⟩ := hloc K m hm ν T hν hT f hf he z a ha hs
  exact AdjointPropagation.relates e H.idle (AdjointEvolution.transport_mem e hν' hm D Q H)
    hO hne hlocal (ContinuousMap.const K b) V

theorem controls_of_recovery (hloc : LocalRecovery) {ω : Set Torus}
    (z : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (hs : 10*a < 1)
    (hl : ControlRegionGeometry.localizationSet z a ⊆
      (PeriodGeometry.torusScale period_pos) ⁻¹' ω) : Controls (field z ha) := by
  have hg := repeated_profiles z ha hl
  have hctrl : ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
      ∀ f : ℝ → L2, PrescribedForce r T f →
      ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
      mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
      ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
      ∃ c : Fin 2 → ℝ → ℝ, Admissible T c ∧ ∃ u : ℝ → L2,
        Solution ν T x (totalForce f (fun _ => field z ha) c) u ∧ Terminal r ε E (u T) y := by
    intro ν T hν hT r f hf x y hx hy hr hmean ε hε E hE
    exact ForcedTerminal.approximate_and_match hg hν hT hf
      (fun _ _ _ _ => family hloc (m := max 2 r) (by omega) hν hT (ForceCost.approximation hf) (free_endpoint hν hf) z ha hs)
      hx hy hr hmean hε E hE
  intro ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hlt
  obtain ⟨c,hc,hwindow,_,u,hu,ht⟩ :=
    FinalControlWindow.final_interval hg hctrl ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hlt
  rw [collapse] at hu
  exact ⟨c 0 + c 1,(hc 0).1.add (hc 1).1,(hc 0).2.1.add (hc 1).2.1,
    (tsupport_add (c 0) (c 1)).trans (union_subset (hwindow 0) (hwindow 1)),u,hu,ht⟩

/-- The one-profile conclusion follows from the local source theorem. -/
theorem one_profile_of_local_recovery (hloc : LocalRecovery)
    {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) : Statement ω := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hnonempty : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨q,hq⟩ := hne
    exact ⟨σ.symm q,by simpa only [mem_preimage,σ.apply_symm_apply] using hq⟩
  obtain ⟨z,a,ha,hs,hl⟩ := ControlRegionGeometry.exists_localized_scale hopen hnonempty
  exact ⟨field z ha,profile z ha hs hl,controls_of_recovery hloc z ha hs hl⟩

end ControlFoundations.ScalarForcing
