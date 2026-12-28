module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FiniteSwitchGronwall
public import FlowAnalysis.PhysicalDifferenceEnergy
public import FlowAnalysis.PhysicalDriftLipschitz
public import FlowAnalysis.RoughPhysicalTrajectories
public import FlowAnalysis.SobolevDerivativeBounds

@[expose] public section

/-!
# L2 uniqueness across physical switching times

The difference equation is obtained by subtracting the actual physical
Navier--Stokes right-hand sides. The transport cancellation and nonnegative
viscosity give the L2 comparison inequality. A bounded spatial derivative
of the comparison solution suffices; no bound on the derivatives of the
other solution occurs in the estimate.

The time argument treats the union of both finite switching sets and uses
the actual continuous L2 traces at the switches and endpoints. This proves
uniqueness on a smooth controlled interval once the standard comparison
solution is supplied. It does not assert energy-class uniqueness from an
arbitrary rough initial state without the stated comparison regularity.
-/

noncomputable section

namespace FlowAnalysis.PhysicalTrajectoryUniqueness

open Set Filter RealSmoothSobolev TorusSobolev TorusFourier PhysicalStress
open PhysicalQuadratic PhysicalEnergy PhysicalEnergyEvolution ViscousProfiles
open PhysicalControlReachability PhysicalDifferenceEnergy CoreTransportSobolev
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

abbrev Plane := ℝ × ℝ

/-- The actual physical value is controlled by its H2 realization. -/
theorem physical_norm_le_H2 (u : Plane → Plane)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hp : ∀ p n, u (p + Periodization.shift 1 n) = u p) (p : Plane) :
    ‖u p‖ ≤ SobolevProduct.embeddingConstant * ‖planarSobolev 2 u hu hp‖ := by
  have h₀ := SobolevProduct.smooth_component_norm_le
    (SobolevLens.ofPeriodicPlanar u hu hp) 0 (LocalTorusForcing.toTorus p)
  have h₁ := SobolevProduct.smooth_component_norm_le
    (SobolevLens.ofPeriodicPlanar u hu hp) 1 (LocalTorusForcing.toTorus p)
  rw [norm_prod_le_iff]
  constructor
  · change ‖((u p).1 : ℂ)‖ ≤ _ at h₀
    simpa only [Complex.norm_real, planarSobolev] using h₀
  · change ‖((u p).2 : ℂ)‖ ≤ _ at h₁
    simpa only [Complex.norm_real, planarSobolev] using h₁

/-- A concrete H3-to-spatial-gradient bound on the genuine planar field. -/
theorem derivativeBound_le_H3 (u : SmoothField) :
    derivativeBound (u : Plane → Plane) ≤
      (4 * Real.pi * SobolevProduct.embeddingConstant) * ‖realize 3 u‖ := by
  have hC : 0 ≤ (4 * Real.pi * SobolevProduct.embeddingConstant) * ‖realize 3 u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      SobolevProduct.embeddingConstant_nonneg) (norm_nonneg _)
  apply csSup_le
  · exact ⟨_, mem_image_of_mem _ (by simp [unitCell, Prod.le_def] : (0 : Plane) ∈ unitCell)⟩
  · rintro q ⟨p, _, rfl⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro d
    have h := physical_norm_le_H2 (TorusSolenoidal.planarDirectional u d)
      (TorusSolenoidal.planarDirectional_contDiff u (smooth u) d)
      (TorusSolenoidal.planarDirectional_periodic u (periodic u) d) p
    have h' := SobolevDerivativeBounds.norm_planarDirectional_le 2 u (smooth u) (periodic u) d
    have hd : |d.1| + |d.2| ≤ 2 * ‖d‖ := by
      have h₀ := norm_fst_le d
      have h₁ := norm_snd_le d
      simp only [Real.norm_eq_abs] at h₀ h₁
      linarith
    calc
      _ ≤ SobolevProduct.embeddingConstant *
          ((2 * Real.pi * (|d.1| + |d.2|)) * ‖realize 3 u‖) :=
        h.trans (mul_le_mul_of_nonneg_left h' SobolevProduct.embeddingConstant_nonneg)
      _ ≤ SobolevProduct.embeddingConstant *
          ((2 * Real.pi * (2 * ‖d‖)) * ‖realize 3 u‖) := by
        gcongr
        exact SobolevProduct.embeddingConstant_nonneg
      _ = _ := by ring

/-- Continuous H3 values on a compact interval automatically give the
comparison bound used below. No spatial-gradient bound is assumed. -/
theorem exists_derivativeBound_of_continuous_H3 (v : ℝ → SmoothField) {a b : ℝ}
    (hc : ContinuousOn (fun t => realize 3 (v t)) (Icc a b)) :
    ∃ D : ℝ, ∀ t ∈ Icc a b, derivativeBound (v t : Plane → Plane) ≤ D := by
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hc
  refine ⟨(4 * Real.pi * SobolevProduct.embeddingConstant) * M, fun t ht => ?_⟩
  exact (derivativeBound_le_H3 (v t)).trans (mul_le_mul_of_nonneg_left (hM t ht)
    (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      SobolevProduct.embeddingConstant_nonneg))

/-- The force cancels exactly in the difference of the actual projected
physical equations. -/
theorem same_force_difference_equation (m : ℕ) (ν : ℝ) (u v f : SmoothField) :
    (rhs m ν u f - rhs m ν v f) + mixed m v (u - v) +
      ν • viscosity m (u - v) + convection m (u - v) = 0 := by
  rw [PhysicalDriftLipschitz.forced_rhs_eq, PhysicalDriftLipschitz.forced_rhs_eq,
    add_sub_add_right_eq_sub]
  exact difference_equation m ν u v

/-- The actual same-force L2 difference inequality. The constant depends
only on the spatial derivative of the comparison field. -/
theorem same_force_energy_bound (ν : ℝ) (hν : 0 ≤ ν) (u v f : SmoothField)
    (hu : ∀ p, divergence (u : Plane → Plane) p = 0)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    2 * (inner ℂ (rhs 0 ν u f - rhs 0 ν v f).val
      (realize 0 (u - v)).val).re ≤
      (4 * derivativeBound (v : Plane → Plane) + 1) *
        ‖(realize 0 (u - v)).val‖ ^ 2 := by
  have hd : ∀ p, divergence (u - v : SmoothField) p = 0 := by
    intro p
    rw [ShiftedRemainderFromFree.divergence_sub, hu, hv, sub_zero]
  have heq := congrArg (fun q : Sobolev ((0 : ℕ) : ℝ) => q.val)
    (same_force_difference_equation 0 ν u v f)
  change (rhs 0 ν u f - rhs 0 ν v f).val + (mixed 0 v (u - v)).val +
    ν • (viscosity 0 (u - v)).val + (convection 0 (u - v)).val = 0 at heq
  have h := physical_energy_derivative_bound 0 v (u - v : SmoothField)
    (smooth v) (smooth (u - v)) (periodic v) (periodic (u - v)) hv hd
    (rhs 0 ν u f - rhs 0 ν v f).val 0 (δ := 1) (by norm_num) hν
    (by simpa only [one_smul, mixed, viscosity, convection] using heq)
  simpa only [realize_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using h

section Rough

variable {r s ν T : ℝ} {E F : Submodule ℝ SmoothField}
  {x x' : Sobolev ((0 : ℕ) : ℝ)} {y : Sobolev r} {z : Sobolev s}
  (w : RoughPhysicalTrajectories.Trajectory r ν E T x y)
  (v : RoughPhysicalTrajectories.Trajectory s ν F T x' z)

def differenceEnergy (t : ℝ) : ℝ := ‖(w.state t).val - (v.state t).val‖ ^ 2

def differenceEnergyDerivative (t : ℝ) : ℝ :=
  2 * (inner ℂ
    (rhs 0 ν (w.smoothState t) (w.force t) - rhs 0 ν (v.smoothState t) (v.force t)).val
    ((w.state t).val - (v.state t).val)).re

theorem differenceEnergy_continuous : Continuous (differenceEnergy w v) := by
  exact (((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp
    w.state_continuous).sub
      ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).continuous.comp
        v.state_continuous)).norm.pow 2

theorem differenceEnergy_hasDerivAt {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hs : t ∉ w.switches ∪ v.switches) :
    HasDerivAt (differenceEnergy w v) (differenceEnergyDerivative w v t) t := by
  have hw := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (RoughPhysicalTrajectories.state_hasDerivAt w ht (fun h => hs (Finset.mem_union_left _ h)))
  have hv := ((TorusSobolev.inclusion ((0 : ℕ) : ℝ) (by norm_num)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (RoughPhysicalTrajectories.state_hasDerivAt v ht (fun h => hs (Finset.mem_union_right _ h)))
  exact norm_sq_hasDerivAt (hw.sub hv)

theorem differenceEnergyDerivative_le (hν : 0 ≤ ν) {t D : ℝ}
    (ht : 0 < t) (hf : w.force t = v.force t)
    (hD : derivativeBound (v.smoothState t : Plane → Plane) ≤ D) :
    differenceEnergyDerivative w v t ≤ (4 * D + 1) * differenceEnergy w v t := by
  have h := same_force_energy_bound ν hν (w.smoothState t) (v.smoothState t) (v.force t)
    (w.state_divergence t ht) (v.state_divergence t ht)
  have he : (w.state t).val - (v.state t).val =
      (realize 0 (w.smoothState t - v.smoothState t)).val := by
    rw [map_sub, w.state_matches t ht, v.state_matches t ht]
    rfl
  unfold differenceEnergyDerivative differenceEnergy
  rw [hf, he]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Quantitative L2 stability on a subinterval. The trajectories may have
different target orders and different switching sets. Their physical force
needs to agree only away from the union of those sets. -/
theorem differenceEnergy_le_exp_mul (hν : 0 ≤ ν) {a b D : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hf : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches → w.force t = v.force t)
    (hD : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches →
      derivativeBound (v.smoothState t : Plane → Plane) ≤ D) :
    differenceEnergy w v b ≤
      Real.exp ((4 * D + 1) * (b - a)) * differenceEnergy w v a := by
  apply FiniteSwitchGronwall.endpoint_le_exp_mul (w.switches ∪ v.switches) hab
    (differenceEnergy_continuous w v).continuousOn
  · intro t ht hs
    exact differenceEnergy_hasDerivAt w v ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩ hs
  · intro t ht hs
    exact differenceEnergyDerivative_le w v hν (lt_of_le_of_lt ha ht.1)
      (hf t ht hs) (hD t ht hs)

/-- Equality at the left endpoint propagates to the right endpoint,
including a switching time. No integral-solution or uniqueness conclusion
is assumed in this theorem. -/
theorem state_eq_of_same_initial (hν : 0 ≤ ν) {a b D : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hf : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches → w.force t = v.force t)
    (hD : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches →
      derivativeBound (v.smoothState t : Plane → Plane) ≤ D)
    (hstart : w.state a = v.state a) : w.state b = v.state b := by
  have h := differenceEnergy_le_exp_mul w v hν ha hab hb hf hD
  have hzero : differenceEnergy w v a = 0 := by simp [differenceEnergy, hstart]
  rw [hzero, mul_zero] at h
  unfold differenceEnergy at h
  have hn : ‖(w.state b).val - (v.state b).val‖ = 0 := by
    nlinarith [norm_nonneg ((w.state b).val - (v.state b).val)]
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Uniqueness on the entire closed comparison interval, with the actual
continuous L2 value retained at every finite switch. -/
theorem state_eq_on_interval (hν : 0 ≤ ν) {a b D : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T)
    (hf : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches → w.force t = v.force t)
    (hD : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches →
      derivativeBound (v.smoothState t : Plane → Plane) ≤ D)
    (hstart : w.state a = v.state a) :
    ∀ t ∈ Icc a b, w.state t = v.state t := by
  intro t ht
  apply state_eq_of_same_initial w v hν ha ht.1 (ht.2.trans hb)
  · exact fun q hq hs => hf q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs
  · exact fun q hq hs => hD q ⟨hq.1, lt_of_lt_of_le hq.2 ht.2⟩ hs
  · exact hstart

/-- The regularity premise is only continuity of the comparison field in
H3 on the closed interval; its gradient bound is proved above. -/
theorem state_eq_on_interval_of_continuous_H3 (hν : 0 ≤ ν) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T)
    (hf : ∀ t ∈ Ioo a b, t ∉ w.switches ∪ v.switches → w.force t = v.force t)
    (hc : ContinuousOn (fun t => realize 3 (v.smoothState t)) (Icc a b))
    (hstart : w.state a = v.state a) :
    ∀ t ∈ Icc a b, w.state t = v.state t := by
  obtain ⟨D, hD⟩ := exists_derivativeBound_of_continuous_H3 v.smoothState hc
  exact state_eq_on_interval w v hν ha hb hf
    (fun t ht _ => hD t ⟨ht.1.le, ht.2.le⟩) hstart

end Rough

end FlowAnalysis.PhysicalTrajectoryUniqueness
