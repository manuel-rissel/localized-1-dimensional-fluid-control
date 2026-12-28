module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.FourierGalerkinDerivatives
public import FlowAnalysis.SmoothEvolutionUniqueness

@[expose] public section

/-!
# Gluing actual finite-horizon solutions into global smooth evolution

Uniqueness identifies choices on overlapping intervals. At negative times we
use the linear extension with the actual initial Navier--Stokes derivative.
Its one-sided derivative agrees with the forward derivative at zero, so the
required HasDerivAt statement at the initial time is genuine.
-/

noncomputable section

namespace FlowAnalysis.SmoothEvolutionGluing

open Set Filter RealSmoothSobolev TorusSobolev PhysicalStress
open PhysicalControlReachability FourierGalerkinDerivatives
open CanonicalLinearizedProjection PhysicalForcedReference
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 200000

abbrev Plane := ℝ × ℝ

theorem rhsField_divergence (ν : ℝ) (v f : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
    ∀ p, divergence (rhsField ν v f : Plane → Plane) p = 0 := by
  apply PhysicalPhaseSpace.divergence_zero_of_projection_realize 0
  rw [realize_rhsField]
  unfold rhs PhysicalQuadratic.selfConvection PhysicalQuadratic.projectedTransport
  simp only [map_sub, projection_idempotent]
  have hsmul := ((projection ((0 : ℕ) : ℝ)).restrictScalars ℝ).map_smul ν
    (ViscousProfiles.viscousSobolev 0 v (smooth v) (periodic v))
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hsmul
  rw [hsmul, ViscousProfiles.projection_viscousSobolev 0 v (smooth v) (periodic v) hv]

/-- Finite-horizon physical solutions determine one global forward curve;
all solution comparisons and the derivative at zero are proved here. -/
theorem exists_global_curve {ν : ℝ} (hν : 0 ≤ ν) (v : SmoothField)
    (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (f : ℝ → SmoothField)
    (hfinite : ∀ T : ℝ, 0 < T → ∃ u : ℝ → SmoothField,
      u 0 = v ∧
      (∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0) ∧
      ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (u s))
        (rhs m ν (u t) (f t)) (Icc 0 T) t) :
    ∃ u : ℝ → SmoothField, u 0 = v ∧
      (∀ t p, divergence (u t : Plane → Plane) p = 0) ∧
      ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (u s))
        (rhs m ν (u t) (f t)) t := by
  choose w hw₀ hwd hwe using hfinite
  have hwc (T : ℝ) (hT : 0 < T) (m : ℕ) :
      ContinuousOn (fun t => realize m (w T hT t)) (Icc 0 T) :=
    fun t ht => (hwe T hT m t ht).continuousWithinAt
  have hcompare (T Q : ℝ) (hT : 0 < T) (hQ : 0 < Q)
      (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (htQ : t ≤ Q) :
      w T hT t = w Q hQ t := by
    have hsubT : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right htT
    have hsubQ : Icc (0 : ℝ) t ⊆ Icc 0 Q := Icc_subset_Icc_right htQ
    exact SmoothEvolutionUniqueness.curve_eq_on_interval hν (w T hT) (w Q hQ) f ∅
      ((hwc T hT 0).mono hsubT) ((hwc Q hQ 0).mono hsubQ)
      ((hwc Q hQ 3).mono hsubQ)
      (fun s hs _ => hwd T hT s (hsubT (mem_Icc_of_Ioo hs)))
      (fun s hs _ => hwd Q hQ s (hsubQ (mem_Icc_of_Ioo hs)))
      (fun s hs _ => (hwe T hT 0 s (hsubT (mem_Icc_of_Ioo hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le htT)))
      (fun s hs _ => (hwe Q hQ 0 s (hsubQ (mem_Icc_of_Ioo hs))).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le htQ)))
      (by rw [hw₀ T hT, hw₀ Q hQ]) t ⟨ht, le_rfl⟩
  let r := rhsField ν v (f 0)
  let U : ℝ → SmoothField := fun t =>
    if ht : 0 ≤ t then w (t + 1) (by linarith) t else v + t • r
  have hU₀ : U 0 = v := by
    dsimp only [U]
    rw [dite_eq_left le_rfl]
    exact hw₀ _ _
  have hlocal (T : ℝ) (hT : 0 < T) : EqOn U (w T hT) (Icc 0 T) := by
    intro t ht
    dsimp only [U]
    rw [dite_eq_left ht.1]
    exact hcompare (t + 1) T (by linarith [ht.1]) hT t ht.1 (by linarith) ht.2
  have hnegative : EqOn U (fun t => v + t • r) (Iic 0) := by
    intro t ht
    by_cases ht' : 0 ≤ t
    · have he : t = 0 := le_antisymm ht ht'
      subst t
      simpa only [zero_smul, add_zero] using hU₀
    · exact dite_eq_right ht'
  refine ⟨U, hU₀, ?_, ?_⟩
  · intro t p
    by_cases ht : 0 ≤ t
    · dsimp only [U]
      rw [dite_eq_left ht]
      exact hwd (t + 1) (by linarith) t ⟨ht, by linarith⟩ p
    · rw [hnegative (le_of_not_ge ht)]
      rw [PhysicalPhaseSpace.divergence_add, PhysicalPhaseSpace.divergence_smul,
        hv p, rhsField_divergence ν v (f 0) hv p, mul_zero, add_zero]
  · intro m t ht
    rcases ht.eq_or_lt with rfl | ht
    · have hright₀ := (hwe 1 (by norm_num) m 0 (by constructor <;> norm_num)).congr
        (fun s hs => congrArg (realize m) (hlocal 1 (by norm_num) hs))
        (congrArg (realize m) (hlocal 1 (by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)))
      rw [hw₀ 1 (by norm_num)] at hright₀
      have hright := hright₀.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num))
      have hline : HasDerivAt (fun s : ℝ => realize m (v + s • r)) (realize m r) 0 := by
        simpa only [map_add, map_smul, zero_add, one_smul, id_eq] using
          (hasDerivAt_const (0 : ℝ) (realize m v)).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (realize m r))
      have hleft := hline.hasDerivWithinAt.congr
        (fun s hs => congrArg (realize m) (hnegative hs))
        (congrArg (realize m) (hnegative (show (0 : ℝ) ∈ Iic 0 by norm_num)))
      have hr : realize m r = rhs m ν v (f 0) := realize_rhsField m ν v (f 0)
      rw [hr] at hleft
      have h := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
      simpa only [hU₀] using h
    · have htT : t < t + 1 := by linarith
      have hT : 0 < t + 1 := by linarith
      have heq : (fun s => realize m (U s)) =ᶠ[𝓝 t]
          (fun s => realize m (w (t + 1) hT s)) :=
        Filter.eventually_of_mem (Icc_mem_nhds ht htT)
          (fun s hs => congrArg (realize m) (hlocal (t + 1) hT hs))
      have hd := ((hwe (t + 1) hT m t ⟨ht.le, htT.le⟩).hasDerivAt
        (Icc_mem_nhds ht htT)).congr_of_eventuallyEq heq
      rw [← hlocal (t + 1) hT ⟨ht.le, htT.le⟩] at hd
      exact hd

/-- This construction will be instantiated by the proved Galerkin limit
existence theorem; the finite-horizon hypothesis has only actual PDE data. -/
def dataOfFinite {ν : ℝ} (hν : 0 ≤ ν)
    (hfinite : ∀ v : SmoothField, (∀ p, divergence (v : Plane → Plane) p = 0) →
      ∀ (F : Family) (T : ℝ), 0 < T → ∃ u : ℝ → SmoothField,
        u 0 = v ∧
        (∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0) ∧
        ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (u s))
          (rhs m ν (u t) (PhysicalForcedReference.field F t)) (Icc 0 T) t) :
    SmoothForcedEvolution.Data ν := by
  classical
  let curve : SmoothField → Family → ℝ → SmoothField := fun v F =>
    if hv : ∀ p, divergence (v : Plane → Plane) p = 0 then
      Classical.choose (exists_global_curve hν v hv (PhysicalForcedReference.field F) (hfinite v hv F))
    else fun _ => v
  have hprops (v : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) (F : Family) :
      curve v F 0 = v ∧
      (∀ t p, divergence (curve v F t : Plane → Plane) p = 0) ∧
      ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (curve v F s))
        (rhs m ν (curve v F t) (PhysicalForcedReference.field F t)) t := by
    dsimp only [curve]
    rw [dite_eq_left hv]
    exact Classical.choose_spec (exists_global_curve hν v hv (PhysicalForcedReference.field F) (hfinite v hv F))
  exact {
    curve := curve
    initial := fun v F => by
      by_cases hv : ∀ p, divergence (v : Plane → Plane) p = 0
      · exact (hprops v hv F).1
      · simp only [curve, dite_eq_right hv]
    divergence := fun v hv F t _ => (hprops v hv F).2.1 t
    hasDerivAt := fun v hv F m t ht => (hprops v hv F).2.2 m t ht }

/-- A constant physical force is a jointly smooth periodic forcing family. -/
def constantFamily (f : SmoothField) : Family where
  value := fun _ => f
  smooth := (smooth f).comp contDiff_snd
  periodic := fun _ => periodic f

@[simp] theorem field_constantFamily (f : SmoothField) (t : ℝ) :
    PhysicalForcedReference.field (constantFamily f) t = f := by
  apply Subtype.ext
  rfl

/-- The same finite-horizon existence result supplies the constant-force
interface, including the required solenoidal negative-time extension. -/
def constantDataOfFinite {ν : ℝ} (hν : 0 ≤ ν)
    (hfinite : ∀ v : SmoothField, (∀ p, divergence (v : Plane → Plane) p = 0) →
      ∀ (F : Family) (T : ℝ), 0 < T → ∃ u : ℝ → SmoothField,
        u 0 = v ∧
        (∀ t ∈ Icc 0 T, ∀ p, divergence (u t : Plane → Plane) p = 0) ∧
        ∀ m t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => realize m (u s))
          (rhs m ν (u t) (PhysicalForcedReference.field F t)) (Icc 0 T) t) :
    DirectPhysicalAvailability.ConstantForceData ν := by
  classical
  have hconst (v f : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
      ∃ u : ℝ → SmoothField, u 0 = v ∧
        (∀ t p, divergence (u t : Plane → Plane) p = 0) ∧
        ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (u s)) (rhs m ν (u t) f) t := by
    apply exists_global_curve hν v hv (fun _ => f)
    intro T hT
    simpa only [field_constantFamily] using hfinite v hv (constantFamily f) T hT
  let curve : SmoothField → SmoothField → ℝ → SmoothField := fun v f =>
    if hv : ∀ p, divergence (v : Plane → Plane) p = 0 then
      Classical.choose (hconst v f hv) else fun _ => v
  have hprops (v f : SmoothField) (hv : ∀ p, divergence (v : Plane → Plane) p = 0) :
      curve v f 0 = v ∧
      (∀ t p, divergence (curve v f t : Plane → Plane) p = 0) ∧
      ∀ m t, 0 ≤ t → HasDerivAt (fun s => realize m (curve v f s)) (rhs m ν (curve v f t) f) t := by
    dsimp only [curve]
    rw [dite_eq_left hv]
    exact Classical.choose_spec (hconst v f hv)
  exact {
    curve := curve
    initial := fun v f => by
      by_cases hv : ∀ p, divergence (v : Plane → Plane) p = 0
      · exact (hprops v f hv).1
      · simp only [curve, dite_eq_right hv]
    divergence := fun v f hv => (hprops v f hv).2.1
    hasDerivAt := fun v f hv => (hprops v f hv).2.2 }

end FlowAnalysis.SmoothEvolutionGluing
