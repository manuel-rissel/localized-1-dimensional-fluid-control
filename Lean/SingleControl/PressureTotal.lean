module
public import SingleControl.PressureClosed
public import Planar.WallData.Solution
public import Boundary.AllTests

/-! # Total pressure on positive-time physical and controlled solutions -/
@[expose] public noncomputable section
namespace SingleControl.Pressure
open Filter Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev Topology ENNReal NNReal InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {D : Set Vec}

open Planar.ArcControl SingleControl.Wall
variable {ν T : ℝ} {U A F : ℝ → H Ω}
local notation "τ" => volume.restrict (Ioo (0:ℝ) T)

/-- A time distribution of spatial H¹ potentials with zero spatial mean. -/
def Total (dom : Domain Ω Γ) (T : ℝ) (U A : ℝ → H Ω)
    (P : TimeTest T →L[ℝ] H¹(region Ω)) : Prop :=
  ∀ χ, (∫ x in region Ω, wkpBaseCoordinateCLM (P χ) x) = 0 ∧
    pull dom.isOpen (∇ (P χ)) = (∫ t in Ioo 0 T, deriv χ t • U t) -
      turnField Ω (∫ t in Ioo 0 T, χ t • A t)

theorem total_of_curl (dom : Domain Ω Γ) (hU : ContinuousOn U (Icc 0 T))
    (ha : ∀ a : ℝ, 0 < a → MemLp A 2 (volume.restrict (Icc a T)))
    (h : ∀ (χ : TimeTest T) (q : TestSpace Ω),
      (∫ t in Ioo 0 T, deriv χ t * ⟪testGrad Ω q,turnField Ω (U t)⟫_ℝ +
       χ t * ⟪testGrad Ω q,A t⟫_ℝ) = 0) :
    ∃ P, Total dom T U A P := by
  have hu := local_time (u := U) (T := T) fun a h =>
    hU.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Icc_subset_Icc_left h.le)
  have hl := local_time ha
  obtain ⟨P,hP,hg⟩ := potential dom
  exact ⟨P.comp (rotational T U A),fun χ => ⟨hP _,(hg _ (rotational_closed hu hl χ (h χ))).trans
    (rotational_apply hu hl χ)⟩⟩

theorem motion_total (dom : Domain Ω Γ) {c : Arcs Ω Γ} {p : Densities c} {φ α : ℝ → ℝ}
    (m : Motion p φ ν T F α) (hf : MemLp F 2 τ) {B : ℝ → H Ω} (hb : m.Transport B) :
    ∃ P, Total dom T m.U (m.totalFlux B) P := by
  apply total_of_curl dom m.continuous (fun _ ha => m.totalFlux_memLp hb hf ha)
  intro χ q
  have he := (m.curl_weak dom q χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset).2
  refine (integral_congr_ae ?_).trans he
  filter_upwards [m.totalFlux_pair hb q,ae_restrict_mem measurableSet_Ioo] with t ht ht'
  rw [ht,m.rotated_identity q (Ioo_subset_Ioc_self ht')]

theorem controlled_total (dom : Domain Ω Γ) {z : ℝ → Scalar Ω} {u : ℝ → H1 Ω}
    (hu : ContinuousOn U (Icc 0 T)) (he : ∀ t ∈ Icc 0 T, (u t).val 0 = U t)
    (hc : ∀ t ∈ Icc 0 T, IsCurl (u t) (z t))
    (hA : MemLp A 2 (volume.restrict (Icc (0:ℝ) T))) (hw : WeakFlux T z A) :
    ∃ P, Total dom T U A P := by
  apply total_of_curl dom hu (fun a ha =>
    hA.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_left ha.le)))
  intro χ q
  have hg := hA.integrable (by norm_num)
  apply primitive_time_test (a := ⟪q.val,z 0⟫_ℝ)
    ((innerSL ℝ (testGrad Ω q)).integrable_comp hg) _ χ χ.contDiff χ.tsupport_subset
  intro t ht
  have hi : IntervalIntegrable A volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (f := A) ht.1 enorm_ne_top).mpr
      (IntegrableOn.mono_set hg (Icc_subset_Icc_right ht.2))
  have h₁ : ⟪q.val,z t⟫_ℝ = ⟪testGrad Ω q,turnField Ω (U t)⟫_ℝ := by
    rw [← he t ht]
    exact neg_injective (((curl_force _ (hc t ht) q).symm).trans (MotionCurl.turn_force _ q))
  rw [← h₁,← sub_eq_iff_eq_add',← inner_sub_right,hw q t ht]
  exact ((innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi).symm

end SingleControl.Pressure

