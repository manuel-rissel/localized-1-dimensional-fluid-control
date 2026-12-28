module
public import SingleControl.UniformReturnSpace
public import SingleControl.TorusEvolution
public import SingleControl.EnergyTorusGraph
public import FlowAnalysis.SobolevFourierTail

/-! # Relative compactness of one-derivative balls in periodic kinetic energy -/

@[expose] public noncomputable section
namespace SingleControl.UniformPeriodic
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.PhysicalObservations (realization realization_realize physical)
open PhysicalPhaseSpace (smoothStates solenoidalFields mem_smoothStates_iff)
open RealSmoothSobolev (SmoothField realize smooth periodic)
open TorusSobolev (Sobolev)
open UniformReturn
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

open SobolevFourierTail TorusFourier FourierLeray RealSobolevDensity

def band (S : Finset Frequency) : Submodule ℂ (Sobolev ((0 : ℕ) : ℝ)) where
  carrier := {x | ∀ k ∉ S, fourier x.val k = 0}
  zero_mem' := by
    intro k _
    change fourier 0 k = 0
    simp
  add_mem' := by
    intro x y hx hy k hk
    change fourier (x.val + y.val) k = 0
    rw [map_add,lp.coeFn_add,Pi.add_apply,hx k hk,hy k hk,add_zero]
  smul_mem' := by
    intro c x hx k hk
    change fourier (c • x.val) k = 0
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply,hx k hk,smul_zero]

theorem band_finite (S : Finset Frequency) : FiniteDimensional ℂ (band S) := by
  let f : band S →ₗ[ℂ] (↥S → Coefficient) :=
    { toFun := fun x k => fourier x.val.val k.val
      map_add' := fun x y => by
        funext k
        change fourier (x.val.val + y.val.val) k.val = _
        rw [map_add]
        rfl
      map_smul' := fun c x => by
        funext k
        change fourier (c • x.val.val) k.val = _
        rw [map_smul]
        rfl }
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply fourier.injective
  apply lp.ext
  funext k
  by_cases hk : k ∈ S
  · exact congrFun h ⟨k,hk⟩
  exact (x.property k hk).trans (y.property k hk).symm

def regularBall (B : ℝ) : Set (Sobolev ((0 : ℕ) : ℝ)) :=
  {x | ∃ y : Sobolev (((0 : ℕ) : ℝ)+1), x.val = y.val ∧ ‖y‖ ≤ B}

theorem zero_norm : ∀ z : Sobolev ((0 : ℕ) : ℝ), ‖z‖ = ‖z.val‖ := by
  rw [Nat.cast_zero]
  exact SobolevScale.norm_zero_eq_underlying

theorem compact_approximation (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set (Sobolev ((0 : ℕ) : ℝ)), IsCompact L ∧
    ∀ x ∈ regularBall B, ∃ y ∈ L, dist x y < ε := by
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using inverse_radius_tendsto_zero.mul_const B
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let S := box N
  let := band_finite S
  let := FiniteDimensional.proper ℂ (band S)
  refine ⟨_,(isCompact_closedBall (0 : band S) B).image continuous_subtype_val,?_⟩
  rintro x ⟨y,he,hy⟩
  have hm : truncate (↑(0 : ℕ)) S x.val ∈ band S := by
    intro k hk
    change fourier (truncateL2 S x.val) k = 0
    simp [truncateL2_fourier,hk]
  refine ⟨_,⟨⟨_,hm⟩,?_,rfl⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    have hx : ‖x‖ ≤ ‖y‖ := by
      rw [zero_norm,he]
      exact TorusSobolev.underlying_norm_le (by norm_num) y
    exact (truncate_norm_le (↑(0 : ℕ)) S x).trans (hx.trans hy)
  rw [dist_eq_norm]
  exact ((tail_norm_le (Finset.Subset.refl S) x y he).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))).trans_lt hN

theorem regular_totallyBounded (B : ℝ) : TotallyBounded (regularBall B) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨L,hL,ha⟩ := compact_approximation B (half_pos hε)
  obtain ⟨t,ht,hd⟩ := Metric.totallyBounded_iff.mp hL.totallyBounded _ (half_pos hε)
  refine ⟨t,ht,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := ha x hx
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hd hy)
  exact mem_iUnion₂.mpr ⟨z,hz,(dist_triangle _ y _).trans_lt
    ((add_lt_add hxy (Metric.mem_ball.mp hyz)).trans_eq (add_halves ε))⟩

abbrev X := ↥(phase 0)

theorem compact_ball (B : ℝ) : ∃ L : Set X, IsCompact L ∧
    ∀ x : X, ∀ y : Sobolev ((1:ℕ):ℝ), x.val.val = y.val → ‖y‖ ≤ B → x ∈ L := by
  let := ForcedEvolution.phase_complete 0
  have h : TotallyBounded {x : X | x.val ∈ regularBall B} :=
    totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing
      (regular_totallyBounded B)
  refine ⟨_,h.closure.isCompact_of_isClosed isClosed_closure,?_⟩
  intro x y e hy
  apply subset_closure
  change x.val ∈ regularBall B
  have he : (↑(0 : ℕ) : ℝ)+1 = ↑(1:ℕ) := by norm_num
  exact ⟨he.symm ▸ y,
    e.trans (by
      generalize (↑(0 : ℕ) : ℝ)+1 = r at he ⊢
      subst r
      rfl),
    by
      generalize (↑(0 : ℕ) : ℝ)+1 = r at he ⊢
      subst r
      exact hy⟩

end SingleControl.UniformPeriodic
