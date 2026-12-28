module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FixedMean.Availability
public import Planar.FixedMean.Coordinates
public import Planar.FixedMean.Clock

/-! # The availability test on the physical mean-zero velocity space

The test uses the ordinary physical H¹ norm and the prescribed force on
the original clock. The total velocity at each endpoint is the sum of a
mean-zero fluctuation and the constant field determined by (2.6).
-/

@[expose] public noncomputable section
namespace Planar.FixedMean
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.PhysicalObservations (realization)
open Planar.Linearised.Periodic
open Planar.Approximation.Periodic (M)
open Planar.ContinuousControls (Reach)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] {K : Type} [MetricSpace K] [CompactSpace K]
  {G : ι → C(Torus,Plane)} {ν T a b : ℝ} {f : ℝ → L2}

/-- Include a physical mean-zero velocity in the full unit phase. -/
def normalize : H1.State →L[ℝ] Phase := zeroPhase.subtypeL.comp coordinates.symm.toContinuousLinearMap

theorem normalize_field (w : H1.State) : realization 1 (normalize w).val = H1.field w := by
  change realization 1 (coordinates.symm w).val.val = _
  rw [← coordinates_field,coordinates.apply_symm_apply]

theorem normalize_average (w : H1.State) : average (normalize w) = 0 := by
  rw [average_apply,normalize_field,(H1.physical w).2.1,map_zero]

theorem normalize_restore (x : L2) (f : ℝ → L2) (t : ℝ) (w : H1.State) :
    realization 1 (normalize w + meanPath x f t).val =
      H1.field w + toL2 (Momentum.constantField (M x f t)) := by
  rw [Submodule.coe_add,map_add,normalize_field,meanPath_physical]

def normalizeFamily : C(K,H1.State) →L[ℝ] C(K,Phase) :=
  ContinuousLinearMap.compLeftContinuous ℝ K normalize

omit [CompactSpace K] in
theorem normalizeFamily_apply (v : C(K,H1.State)) (p : K) :
    normalizeFamily v p = normalize (v p) := rfl

omit [CompactSpace K] in
theorem exists_physical (v : C(K,Phase)) (hv : ∀ p, average (v p) = 0) :
    ∃ w : C(K,H1.State), normalizeFamily w = v := by
  let u : C(K,↥zeroPhase) := ⟨fun p => ⟨v p,(mem_zeroPhase _).mpr
    ((erase_eq_self_iff _).mpr (hv p))⟩,v.continuous.subtype_mk _⟩
  refine ⟨⟨fun p => coordinates (u p),coordinates.continuous.comp u.continuous⟩,?_⟩
  ext1 p
  change (coordinates.symm (coordinates (u p))).val = v p
  rw [coordinates.symm_apply_apply]
  rfl

/-- The actual H¹ error in the availability condition, with the volume factor and velocity
scaling both accounted for. -/
theorem physical_error (u v : C(K,H1.State)) :
    (⨆ p, hsNorm 1 (H1.field (u p) - H1.field (v p))) =
      period^2 * dist (normalizeFamily u) (normalizeFamily v) := by
  rw [dist_eq_norm,ContinuousMap.norm_eq_iSup_norm,Real.mul_iSup_of_nonneg (sq_nonneg _)]
  apply iSup_congr
  intro p
  rw [← H1.field.map_sub,ContinuousMap.sub_apply,normalizeFamily_apply,normalizeFamily_apply,
    ← normalize.map_sub,pow_two,mul_assoc]
  have h := coordinates_norm (coordinates.symm (u p - v p))
  rw [coordinates.apply_symm_apply] at h
  exact h

theorem physical_convergence (v : ℕ → C(K,H1.State)) (u : C(K,H1.State)) :
    Tendsto (fun n => ⨆ p, hsNorm 1 (H1.field (v n p) - H1.field (u p))) atTop (𝓝 0) ↔
      Tendsto (fun n => normalizeFamily (v n)) atTop (𝓝 (normalizeFamily u)) := by
  simp only [physical_error]
  rw [tendsto_iff_dist_tendsto_zero (f := fun n => normalizeFamily (v n))]
  constructor
  · intro h
    have hp := sq_pos_of_pos period_pos
    have hi := h.const_mul (period^2)⁻¹
    rw [mul_zero] at hi
    exact hi.congr' (Eventually.of_forall fun n => inv_mul_cancel_left₀ hp.ne' _)
  · intro h
    simpa only [mul_zero] using h.const_mul (period^2)

/-- One family of physical Navier–Stokes solutions on the original interval
with a single compact support inside it. The solution definition reads
the trajectory on the translated interval [0,b-a]. -/
def onInterval (G : ι → C(Torus,Plane)) (ν T : ℝ) (x : L2) (f : ℝ → L2) (a b : ℝ)
    (u w : C(K,H1.State)) : Prop :=
  ∃ α : K → ι → ℝ → ℝ, Approximation.SignalsOn T a b α ∧
    (∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo a b ∧ ∀ p i, tsupport (α p i) ⊆ B) ∧
    ∀ p, ∃ v : ℝ → L2,
      v a = H1.field (u p) + toL2 (Momentum.constantField (M x f a)) ∧
      v b = H1.field (w p) + toL2 (Momentum.constantField (M x f b)) ∧
      Solution ν (b-a) (v a) (fun r => FiniteControls.total f G (α p) (a+r)) (fun r => v (a+r))

omit [CompactSpace K] in
theorem onInterval_iff (x : L2) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (u w : C(K,H1.State)) :
    onInterval G ν T x f a b u w ↔ Reach G ν f a b
      (fun p => realization 1 (normalizeFamily u p + meanPath x f a).val)
      (fun p => realization 1 (normalizeFamily w p + meanPath x f b).val) := by
  rw [reach_iff_absolute ha hb,and_iff_right hab]
  simp only [normalizeFamily_apply,normalize_restore]
  constructor
  · rintro ⟨α,hα,hs,hv⟩
    refine ⟨α,hα,hs,fun p => ?_⟩
    obtain ⟨v,h₁,h₂,h⟩ := hv p
    exact ⟨v,h₁,h₂,h₁ ▸ h⟩
  · rintro ⟨α,hα,hs,hv⟩
    refine ⟨α,hα,hs,fun p => ?_⟩
    obtain ⟨v,h₁,h₂,h⟩ := hv p
    exact ⟨v,h₁,h₂,h₁.symm ▸ h⟩

/-- The test from the availability condition on physical fluctuations in V₀¹. All occurrences of
the H¹ norm are measured after the change to period 2π. -/
def PhysicalTest (G : ι → C(Torus,Plane)) (ν T : ℝ) (x : L2) (f : ℝ → L2)
    (z : C(K,H1.State)) : Prop :=
  ∀ u : C(K,H1.State), ∀ a b : ℕ → ℝ,
    (∀ n, 0 ≤ a n ∧ b n ≤ T ∧ a n < b n) →
    Tendsto (fun n => b n - a n) atTop (𝓝 0) →
    ∀ v : ℕ → C(K,H1.State),
      Tendsto (fun n => ⨆ p, hsNorm 1 (H1.field (v n p) - H1.field (u p))) atTop (𝓝 0) →
    ∃ w : ℕ → C(K,H1.State), (∀ n, onInterval G ν T x f (a n) (b n) (v n) (w n)) ∧
      Tendsto (fun n => ⨆ p, hsNorm 1 (H1.field (w n p) - H1.field (u p) - H1.field (z p)))
        atTop (𝓝 0)

theorem Data.physical_iff (D : Data G ν T f) (x : L2) (z : C(K,H1.State)) :
    D.shift x (normalizeFamily z) ↔ PhysicalTest G ν T x f z := by
  rw [D.sequential_iff]
  unfold PhysicalTest
  simp only [sub_sub,← H1.field.map_add,← ContinuousMap.add_apply,physical_convergence]
  constructor
  · intro h u a b hab ht v hv
    obtain ⟨y,hy,hy'⟩ := h (normalizeFamily u) (fun p => normalize_average (u p)) a b hab ht
      (fun n => normalizeFamily (v n)) (fun n p => normalize_average (v n p)) hv
    choose w hw using fun n => exists_physical (y n) (hy n).1
    refine ⟨w,?_,?_⟩
    · intro n
      rw [onInterval_iff x (hab n).1 (hab n).2.2.le (hab n).2.1,hw n]
      exact (hy n).2
    · simpa only [hw,normalizeFamily.map_add] using hy'
  · intro h u hu a b hab ht v hv hv'
    obtain ⟨u₀,rfl⟩ := exists_physical u hu
    choose v₀ he using fun n => exists_physical (v n) (hv n)
    obtain ⟨w,hw,hw'⟩ := h u₀ a b hab ht v₀ (by simpa only [he] using hv')
    refine ⟨fun n => normalizeFamily (w n),fun n => ⟨fun p => normalize_average (w n p),?_⟩,?_⟩
    · rw [← he n]
      exact (onInterval_iff x (hab n).1 (hab n).2.2.le (hab n).2.1 _ _).mp (hw n)
    · rwa [normalizeFamily.map_add] at hw'

theorem Data.available_physical_iff (D : Data G ν T f) (x : L2) (z : H1.State) :
    normalize z ∈ D.available x ↔ ∀ (K : Type) [MetricSpace K] [CompactSpace K]
      (a : C(K,ℝ)), PhysicalTest G ν T x f (a • ContinuousMap.const K z) := by
  have hz := (mem_zeroPhase _).mpr ((erase_eq_self_iff _).mpr (normalize_average z))
  rw [D.available_iff,and_iff_right hz]
  have he (K : Type) [MetricSpace K] (a : C(K,ℝ)) :
      normalizeFamily (a • ContinuousMap.const K z) = a • ContinuousMap.const K (normalize z) :=
    ContinuousMap.ext fun p => normalize.map_smul (a p) z
  constructor
  · intro h K _ _ a
    apply (D.physical_iff x _).mp
    rw [he]
    exact h K a
  · intro h K _ _ a
    rw [← he,D.physical_iff]
    exact h K a

end Planar.FixedMean
