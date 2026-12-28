module

public import Boundary.BalanceChain

/-!
# The forced Dirichlet equation tested by time-independent smooth functions

The drift is a bounded multiplier in space at almost every time. We only
assume its divergence vanishes against compactly supported tests. Squaring
such a test and passing to the graph closure proves the cancellation for
the transported scalar. The time identity is tested solely against fixed
smooth functions. The energy chain rule is applied after extending the
state constantly and the flux by zero outside the interval.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary

open MeasureTheory Set Filter Spatial
open scoped Topology InnerProductSpace ContDiff

variable {Ω : Set Plane} {ν b S δ : ℝ} {F : ℝ → H Ω}
    {z : ℝ → Scalar Ω} {G A : ℝ → H Ω}

/-- Multiplication by a divergence-free drift. The compact support condition
on tests allows a nonzero normal component of the drift at the boundary. -/
def DriftMultiplier (D : Scalar Ω →L[ℝ] H Ω) : Prop :=
  ∃ U : H Ω, (∀ v : Scalar Ω, ∀ᵐ x ∂volume.restrict Ω, (D v) x = v x • U x) ∧
    ∀ q : Plane → ℝ, ∀ h : ContDiff ℝ (⊤ : ℕ∞) q, ∀ k : HasCompactSupport q,
      tsupport q ⊆ Ω → ⟪gradTest Ω q h k, U⟫_ℝ = 0

variable {D : Scalar Ω →L[ℝ] H Ω}

theorem DriftMultiplier.test (hD : DriftMultiplier D) (u : TestSpace Ω) :
    ⟪testGrad Ω u, D u.val⟫_ℝ = 0 := by
  obtain ⟨U,hU,hdiv⟩ := hD
  let q := representative Ω u
  have hr : Represents u.val q := representative_represents u
  obtain ⟨h,k,hs,he⟩ := hr
  have hk : HasCompactSupport (q*q) := k.mul_right
  have hs' : tsupport (q*q) ⊆ Ω := tsupport_mul_subset_left.trans hs
  have hd := hdiv (q*q) (h.mul h) hk hs'
  have hi : ⟪gradTest Ω (q*q) (h.mul h) hk, U⟫_ℝ =
      2 * ⟪gradTest Ω q h k, D u.val⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [gradTest_ae Ω (q*q) (h.mul h) hk, gradTest_ae Ω q h k,
      hU u.val, he] with x hx hy hu hz
    rw [hx, hy, hu, ← hz]
    have hdq := h.differentiable (by simp) x
    have hdg : gradient (q*q) x = q x • gradient q x + q x • gradient q x := by
      change gradMap (fderiv ℝ (q*q) x) = q x • gradMap (fderiv ℝ q x) +
        q x • gradMap (fderiv ℝ q x)
      rw [fderiv_mul hdq hdq, map_add, map_smul]
    rw [hdg, inner_add_left, real_inner_smul_left, real_inner_smul_right, two_mul]
  change ⟪gradTest Ω q h k, D u.val⟫_ℝ = 0
  linarith

theorem DriftMultiplier.cancel (hD : DriftMultiplier D) {u : Scalar Ω} {g : H Ω}
    (hu : DirichletGraph u g) : ⟪g,D u⟫_ℝ = 0 := by
  obtain ⟨q,hq,hg⟩ := hu
  have hd := D.continuous.continuousAt.tendsto.comp hq
  exact tendsto_nhds_unique (hg.inner (𝕜 := ℝ) hd)
    (tendsto_const_nhds.congr (fun n => (hD.test (q n)).symm))

/-- A weak time derivative in divergence form, tested against the original
space of smooth compactly supported scalars. -/
def WeakFlux (S : ℝ) (z : ℝ → Scalar Ω) (A : ℝ → H Ω) : Prop :=
  ∀ q : TestSpace Ω, ∀ t ∈ Icc 0 S, ⟪q.val, z t - z 0⟫_ℝ =
    ⟪testGrad Ω q, ∫ s in (0:ℝ)..t, A s⟫_ℝ

theorem WeakFlux.graph (hw : WeakFlux S z A) {v : Scalar Ω} {g : H Ω}
    (hv : DirichletGraph v g) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ⟪v, z t - z 0⟫_ℝ = ⟪g, ∫ s in (0:ℝ)..t, A s⟫_ℝ := by
  obtain ⟨q,hq,hg⟩ := hv
  exact tendsto_nhds_unique (hq.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z t - z 0)))
    ((hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := ∫ s in (0:ℝ)..t, A s))).congr
      (fun n => (hw (q n) t ht).symm))

private theorem flux_extension (hS : 0 ≤ S) (A : ℝ → H Ω) (u : ℝ) :
    (∫ s in (0:ℝ)..u, (Icc 0 S).indicator A s) =
      ∫ s in (0:ℝ)..min (max u 0) S, A s := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, intervalIntegral.integral_of_le hu,
      intervalIntegral.integral_of_le (le_min hu hS), ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Icc_inter_Icc, sup_idem]
  · rw [max_eq_right hu, min_eq_left hS, intervalIntegral.integral_same,
      intervalIntegral.integral_of_ge hu, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, sup_eq_right.mpr hu,
      inf_eq_left.mpr hS]
    simp


/-- It suffices to have the weak increment identity on the subspace occupied
by the trajectory. In particular this includes a finite Galerkin space. -/
theorem chain_of_increments (hz : ContinuousOn z (Icc 0 S))
    (ha : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hg : MemLp G 2 (volume.restrict (Icc 0 S)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ u ∈ Icc 0 S,
      ⟪z t, z u - z 0⟫_ℝ = ⟪G t, ∫ s in (0:ℝ)..u, A s⟫_ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖z s‖^2 - ‖z 0‖^2 = 2 * (∫ t in (0:ℝ)..s, ⟪G t,A t⟫_ℝ) := by
  have hS := hs.1.trans hs.2
  let c (t : ℝ) := min (max t 0) S
  have hc (t : ℝ) : c t ∈ Icc 0 S := ⟨le_min (le_max_right _ _) hS, min_le_right _ _⟩
  have he {t : ℝ} (ht : t ∈ Icc 0 S) : c t = t := by
    simp only [c, max_eq_left ht.1, min_eq_left ht.2]
  let v := z ∘ c
  let B := (Icc 0 S).indicator A
  have hb : MemLp B 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr ha
  have hv : Continuous v :=
    hz.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hc
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hg' := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hp : ∀ᵐ t ∂volume.restrict (Icc 0 s), EnergyChain.Paired v G B t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hd] with t ht hgraph
    intro u
    have hi := hgraph _ (hc u)
    have hj := hgraph _ (hsub ht)
    unfold v B
    simp only [Function.comp_apply, he (hsub ht), flux_extension hS, inner_sub_right]
    rw [inner_sub_right] at hi hj
    unfold c at hi
    unfold c
    rw [max_eq_left ht.1, min_eq_left (hsub ht).2]
    linarith only [hi,hj]
  have hi := EnergyChain.chain hs.1 hv hb hg' hp
  have ht : (∫ t in (0:ℝ)..s, ⟪G t,B t⟫_ℝ) = ∫ t in (0:ℝ)..s, ⟪G t,A t⟫_ℝ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro t ht
    change ⟪G t,B t⟫_ℝ = ⟪G t,A t⟫_ℝ
    rw [show B t = A t from indicator_of_mem (hsub ht) A]
  rw [ht] at hi
  simpa only [v, Function.comp_apply, he hs, he (left_mem_Icc.mpr hS)] using hi

theorem WeakFlux.chain (hw : WeakFlux S z A) (hz : ContinuousOn z (Icc 0 S))
    (ha : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hg : MemLp G 2 (volume.restrict (Icc 0 S)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 S), DirichletGraph (z t) (G t))
    {s : ℝ} (hs : s ∈ Icc 0 S) :
    ‖z s‖^2 - ‖z 0‖^2 = 2 * (∫ t in (0:ℝ)..s, ⟪G t,A t⟫_ℝ) := by
  apply chain_of_increments hz ha hg _ hs
  filter_upwards [hd] with t ht using fun _ hu => hw.graph ht hu

/-- At each time the flux pairs with gradients of smooth compactly
supported tests. The three terms are advection, diffusion and curl forcing. -/
def FluxLaw (ν δ : ℝ) (f : H Ω) (u : Scalar Ω) (g a : H Ω) : Prop :=
  ∃ D : Scalar Ω →L[ℝ] H Ω, DriftMultiplier D ∧
    ∀ q : TestSpace Ω, ⟪testGrad Ω q, a⟫_ℝ = ⟪testGrad Ω q, D u⟫_ℝ -
      δ * ν * ⟪testGrad Ω q, g⟫_ℝ - δ * ⟪f,turnField Ω (testGrad Ω q)⟫_ℝ

theorem FluxLaw.power {f : H Ω} {u : Scalar Ω} {g a : H Ω} (h : FluxLaw ν δ f u g a)
    (hu : DirichletGraph u g) :
    ⟪g,a⟫_ℝ = -(δ * ν * ‖g‖^2) - δ * ⟪f, turnField Ω g⟫_ℝ := by
  obtain ⟨D,hD,ht⟩ := h
  have hc := hD.cancel hu
  obtain ⟨q,hq,hg⟩ := hu
  let P (r : H Ω) := ⟪r,D u⟫_ℝ - δ * ν * ⟪r, g⟫_ℝ - δ * ⟪f,turnField Ω r⟫_ℝ
  have hp : Continuous P :=
    ((continuous_id.inner continuous_const).sub
      (continuous_const.mul (continuous_id.inner continuous_const))).sub
      (continuous_const.mul (continuous_const.inner (turnField Ω).continuous))
  have he : ⟪g,a⟫_ℝ = P g := tendsto_nhds_unique
    (hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := a)))
    ((hp.continuousAt.tendsto.comp hg).congr (fun n => (ht (q n)).symm))
  simpa only [P, hc, zero_sub, real_inner_self_eq_norm_sq] using he

/-- The weak Dirichlet equation at a fixed time scale. In particular, the
energy identity is a conclusion of the weak formulation. -/
structure Parabolic (ν b S δ : ℝ) (F : ℝ → H Ω) (z : ℝ → Scalar Ω) (G : ℝ → H Ω) : Prop where
  continuous : ContinuousOn z (Icc 0 S)
  gradient : ∀ᵐ t ∂volume.restrict (Icc 0 S), DirichletGraph (z t) (G t)
  dissipation : MemLp G 2 (volume.restrict (Icc 0 S))
  equation : ∃ A : ℝ → H Ω, MemLp A 2 (volume.restrict (Icc 0 S)) ∧
    WeakFlux S z A ∧ ∀ᵐ t ∂volume.restrict (Icc 0 S),
      FluxLaw ν δ (F (fastTime b S δ t)) (z t) (G t) (A t)


/-- Convert an increment formula and a spatial flux law to the
physical-time energy identity, also for Galerkin approximations. -/
theorem scalarEnergy_of_increments (hz : ContinuousOn z (Icc 0 S))
    (hg : MemLp G 2 (volume.restrict (Icc 0 S)))
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 S), DirichletGraph (z t) (G t))
    (ha : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hl : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      FluxLaw ν δ (F (fastTime b S δ t)) (z t) (G t) (A t))
    (hw : ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ u ∈ Icc 0 S,
      ⟪z t, z u - z 0⟫_ℝ = ⟪G t, ∫ s in (0:ℝ)..u, A s⟫_ℝ) :
    ScalarEnergy ν b S δ F z G := by
  refine ⟨hz.aestronglyMeasurable measurableSet_Icc,hd,hg,?_⟩
  intro s hs
  have hc := chain_of_increments hz ha hg hw hs
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hi : IntervalIntegrable (fun t => ‖G t‖^2) volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    exact IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg) hsub
  have hj : IntervalIntegrable (fun t => ⟪G t,A t⟫_ℝ) volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply IntegrableOn.mono_set (t := Icc 0 S) _ hsub
    refine (hg.norm.integrable_mul ha.norm).mono'
      (hg.aestronglyMeasurable.inner ha.aestronglyMeasurable) ?_
    filter_upwards with t
    simpa only [Real.norm_eq_abs,Pi.mul_apply] using abs_real_inner_le_norm (G t) (A t)
  have he : (∫ t in (0:ℝ)..s, -(δ * ν * ‖G t‖^2) - ⟪G t,A t⟫_ℝ) =
      ∫ t in (0:ℝ)..s, δ * ⟪F (fastTime b S δ t), turnField Ω (G t)⟫_ℝ := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    have hloc : Ioc 0 s ⊆ Icc 0 S := Ioc_subset_Icc_self.trans hsub
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hloc hl,
      ae_restrict_of_ae_restrict_of_subset hloc hd] with t ht hd
    linarith only [ht.power hd]
  have hn : IntervalIntegrable (fun t => -(δ * ν * ‖G t‖^2)) volume 0 s :=
    (hi.const_mul (δ * ν)).neg
  rw [intervalIntegral.integral_sub hn hj,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  linarith only [hc, he]

/-- The tested scalar balance follows at every time, including the endpoints. -/
theorem Parabolic.energy (h : Parabolic ν b S δ F z G) : ScalarEnergy ν b S δ F z G := by
  obtain ⟨A,ha,hw,hl⟩ := h.equation
  apply scalarEnergy_of_increments h.continuous h.dissipation h.gradient ha hl
  filter_upwards [h.gradient] with t ht using fun _ hu => hw.graph ht hu

end LocalizedBoundary
