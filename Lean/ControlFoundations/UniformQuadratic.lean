module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.QuadraticStability
public import ControlFoundations.SmoothFamilyPulse

/-!
# Uniform quadratic approximation on compact parameter spaces

The translating field may depend continuously on a compact parameter
in every high norm. For the incoming state, continuity in the target
norm Hᵐ suffices. For each of finitely many reference states we bound
the shifted free remainder and its stability exponent before choosing
the common duration. No high bound is imposed on perturbed input data.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.UniformQuadratic

open Set Filter Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalQuadratic ShiftedHighBound ShiftedRemainderFromFree PhysicalFreePulse
open PhysicalPulseBounds HigherEnergyEvolution ScaledEstimates

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem common_bounds [Nonempty K] (m n : ℕ) (ν : ℝ) (v : SmoothField)
    (ζ : K → SmoothField) (hc : ∀ k, Continuous (fun p => realize k (ζ p))) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧ ∀ p,
      L ≤ shiftedThreshold n (ζ p) (smooth _) (periodic _) ν ‖realize n v‖ ∧
      shiftedUniformBound n (ζ p) (smooth _) (periodic _) ν ‖realize n v‖ +
        ‖realize n (ζ p)‖ ≤ C ∧
      shiftedConstant m ν ‖realize (m+2) (ζ p)‖
        (shiftedUniformBound n (ζ p) (smooth _) (periodic _) ν ‖realize n v‖) ≤ C := by
  let Y := initialEnergyBound n ‖realize n v‖
  let A := fun p => linearCoefficient n ‖realize (n+3) (ζ p)‖
  let G := fun p => (forcingCoefficient n
    (PhysicalPulseBounds.residualConstant n ν ‖realize (n+2) (ζ p)‖))^2
  have hA : Continuous A := by
    unfold A linearCoefficient backgroundCoefficient
    have := hc (n+3)
    fun_prop
  have hG : Continuous G := by
    unfold G forcingCoefficient PhysicalPulseBounds.residualConstant
    have := hc (n+2)
    fun_prop
  let Z := fun p => highBound Y (A p) (G p)
  have hZ : Continuous Z := by unfold Z highBound highBarrier; fun_prop
  have hpos : ∀ p, 0 < Z p :=
    fun p => highBound_pos (initialEnergyBound_nonneg _ _) (sq_nonneg _) _
  let L := fun p => 1 / (2 * (cubicCoefficient n + 1) * Z p)
  have hL : Continuous L := by
    apply continuous_const.div (continuous_const.mul hZ)
    intro p
    have hcc := cubicCoefficient_nonneg n
    have hp := hpos p
    exact (show 0 < 2 * (cubicCoefficient n + 1) * Z p by positivity).ne'
  let H := fun p => Real.sqrt (Z p)
  have hH : Continuous H := hZ.sqrt
  let C := fun p => max (H p + ‖realize n (ζ p)‖)
    (shiftedConstant m ν ‖realize (m+2) (ζ p)‖ (H p))
  have hC : Continuous C := by
    apply (hH.add (hc n).norm).max
    unfold shiftedConstant PhysicalPulseBounds.residualConstant
    have := hc (m+2)
    fun_prop
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hL.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuousOn
  refine ⟨L q,max B 0,shiftedThreshold_pos n (ζ q) (smooth _) (periodic _) ν _,
    le_max_right _ _,fun p => ⟨hq (mem_univ p),?_⟩⟩
  have h : C p ≤ max B 0 :=
    (le_abs_self _).trans ((hB p (mem_univ p)).trans (le_max_left _ _))
  exact max_le_iff.mp h

private theorem near_reference [Nonempty K] (m : ℕ) (hm : 4 ≤ m)
    {ν : ℝ} (D : SmoothFreeEvolution.Data ν) (hν : 0 < ν)
    (v : SmoothField) (hv : v ∈ solenoidalFields) (ζ : K → SmoothField)
    (hζ : ∀ p, ζ p ∈ solenoidalFields) (hcζ : ∀ n, Continuous (fun p => realize n (ζ p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ (p : K) (u : SmoothField),
      u ∈ solenoidalFields → ‖realize m u - realize m v‖ < ρ →
      ‖realize m (D.curve (u + (Real.sqrt δ)⁻¹ • ζ p) δ) -
        (Real.sqrt δ)⁻¹ • realize m (ζ p) -
        (realize m v - selfConvection m (ζ p) (smooth _) (periodic _))‖ < ε := by
  obtain ⟨L,C,hL,hC,hb⟩ := common_bounds m (m+3) ν v ζ hcζ
  have he := half_pos hε
  obtain ⟨a,ha,hpert⟩ := stable_scaled m hm D hν.le (B := C) he
  let r := (ε/2) / (C+1)
  have hr : 0 < r := div_pos he (by positivity)
  refine ⟨min a (min L (r^2)),lt_min ha (lt_min hL (sq_pos_of_pos hr)),?_⟩
  intro δ hδ hd p u hu hu'
  have hs := ((hd.le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (hb p).1
  have hδ₁ := hs.trans (shiftedThreshold_le_one _ _ _ _ _ _)
  have hr' : Real.sqrt δ < r := (Real.sqrt_lt hδ.le hr.le).mpr
    ((hd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hC' : Real.sqrt δ * C < ε/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < C+1)).mp hr')
  obtain ⟨M,hM,hMδ,hhigh⟩ := high_estimate (m+3) (by omega) D hν.le v (ζ p) hv (hζ p) hδ hs
  have hdiff := hpert hδ hδ₁ hM (hMδ.trans (hb p).2.1)
    (shiftedInitial u (ζ p) δ) (shiftedInitial v (ζ p) δ)
    (shiftedInitial_divergence u _ _ hu (hζ p)) (shiftedInitial_divergence v _ _ hv (hζ p)) hhigh
    (by rw [shiftedInitial,shiftedInitial,map_add,map_add,add_sub_add_right_eq_sub]
        exact hu'.trans_le (min_le_left _ _))
  have hnom := (affine_error_le D m (m+3) (by omega) (by omega)
    v (ζ p) hv (hζ p) hδ hν.le hs 1 ⟨zero_le_one,le_rfl⟩).trans_lt
    ((mul_le_mul_of_nonneg_left (hb p).2.2 (Real.sqrt_nonneg _)).trans_lt hC')
  rw [pulseRemainder,realize_remainder,Real.sq_sqrt hδ.le,mul_one,one_smul] at hnom
  rw [← dist_eq_norm] at hdiff hnom ⊢
  refine (dist_triangle _ (realize m (physicalCurve D v (ζ p) δ δ) -
    (Real.sqrt δ)⁻¹ • realize m (ζ p)) _).trans_lt ?_
  rw [dist_sub_right]
  exact (add_lt_add hdiff hnom).trans_eq (add_halves _)

/-- Uniform approximation of the shifted free endpoint, including the
perturbations in the incoming family made by preceding controls. -/
theorem uniform_endpoint (m : ℕ) (hm : 4 ≤ m) {ν : ℝ} (hν : 0 < ν)
    (v ζ : K → SmoothField) (hv : ∀ p, v p ∈ solenoidalFields)
    (hζ : ∀ p, ζ p ∈ solenoidalFields) (hc : Continuous (fun p => realize m (v p)))
    (hcζ : ∀ n, Continuous (fun p => realize n (ζ p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ (p : K) (u : SmoothField),
      u ∈ solenoidalFields → ‖realize m u - realize m (v p)‖ < ρ →
      ‖realize m ((ConstructedSmoothEvolution.freeData ν hν).curve
        (u + (Real.sqrt δ)⁻¹ • ζ p) δ) - (Real.sqrt δ)⁻¹ • realize m (ζ p) -
        (realize m (v p) - selfConvection m (ζ p) (smooth _) (periodic _))‖ < ε := by
  cases isEmpty_or_nonempty K with
  | inl h => exact ⟨1,zero_lt_one,fun _ _ _ p => isEmptyElim p⟩
  | inr h =>
    let U : C(K,Sobolev (m : ℝ)) := ⟨_,hc⟩
    have he := half_pos hε
    choose a ha hnear using fun q => near_reference m hm
      (ConstructedSmoothEvolution.freeData ν hν) hν (v q) (hv q) ζ hζ hcζ he
    obtain ⟨ρ,hρ,hcover⟩ := SmoothFamily.common_radius U a ha he
    refine ⟨ρ,hρ,?_⟩
    intro δ hδ hd p u hu hu'
    obtain ⟨q,hq,hpq⟩ := hcover p
    have hδq := (hd.trans hq).trans (half_lt_self (ha q))
    have huq : ‖realize m u - realize m (v q)‖ < a q := by
      rw [← dist_eq_norm] at hu' ⊢
      exact (dist_triangle _ (U p) (U q)).trans_lt
        ((add_lt_add (hu'.trans hq) (hpq.trans_le (min_le_left _ _))).trans_eq (add_halves _))
    have hq' := hnear q δ hδ hδq p u hu huq
    rw [← dist_eq_norm] at hq' ⊢
    refine (dist_triangle _ (realize m (v q) -
      selfConvection m (ζ p) (smooth _) (periodic _)) _).trans_lt ?_
    rw [dist_sub_right,dist_comm (realize m (v q))]
    exact (add_lt_add hq' (hpq.trans_le (min_le_right _ _))).trans_eq (add_halves _)

end ControlFoundations.UniformQuadratic
