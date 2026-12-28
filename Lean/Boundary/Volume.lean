module

public import Boundary.Characteristics

/-!
# Change of variables for the retained inlet particles

A label is a point `(y,x)` consisting of the normalized arclength coordinate
and the displacement at entry. Only retained labels contribute. The terminal
position map need only be injective on this Borel set. Its absolute Jacobian
is the cell length times the normalized inlet density. The measurable inverse,
the slicing in `y`, and the transport identity follow from these hypotheses.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Switched
open Set MeasureTheory Spatial

def labels (K : ℝ → Set ℝ) : Set Plane :=
  {u | u.1 ∈ Ioc (1:ℝ) 2 ∧ u.2 ∈ K u.1}

/-- The displacement sections and terminal position map of a single inlet. -/
structure Inlet (d : ℝ) where
  K : ℝ → Set ℝ
  hit : Plane → Plane
  hit_meas : Measurable hit
  labels_meas : MeasurableSet (labels K)
  inj : InjOn hit (labels K)
  diff : ∀ u ∈ labels K, DifferentiableAt ℝ hit u
  jac : ∀ u ∈ labels K, |(fderiv ℝ hit u).det| = d * GatePair.f u.1

namespace Inlet

variable {d : ℝ} (i : Inlet d)

def R : Set Plane := i.hit '' labels i.K

theorem R_meas : MeasurableSet i.R :=
  i.labels_meas.image_of_measurable_injOn i.hit_meas i.inj

theorem inside (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) (x : ℝ) (hx : x ∈ i.K y) :
    i.hit (y,x) ∈ i.R :=
  mem_image_of_mem _ (show (y,x) ∈ labels i.K from ⟨hy,hx⟩)

theorem K_meas (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) : MeasurableSet (i.K y) := by
  have h : Measurable (fun x : ℝ => (y,x)) := measurable_const.prodMk measurable_id
  have he : (fun x : ℝ => (y,x)) ⁻¹' labels i.K = i.K y := by ext x; simp [labels,hy.1,hy.2]
  rw [← he]
  exact h i.labels_meas

/-- Extend the inverse by an arbitrary measurable value outside the image. -/
theorem exists_back : ∃ b : Plane → Plane, Measurable b ∧
    ∀ u ∈ labels i.K, b (i.hit u) = u := by
  have hc : ContinuousOn i.hit (labels i.K) :=
    fun u hu => (i.diff _ hu).continuousAt.continuousWithinAt
  have he := hc.measurableEmbedding i.labels_meas i.inj
  obtain ⟨b,hb,heq⟩ := he.exists_measurable_extend
    (measurable_subtype_coe (p := (· ∈ labels i.K))) (fun _ => inferInstance)
  exact ⟨b,hb,fun u hu => congrFun heq ⟨u,hu⟩⟩

def back : Plane → Plane := i.exists_back.choose

theorem back_meas : Measurable i.back := i.exists_back.choose_spec.1

theorem inverse (y : ℝ) (hy : y ∈ Ioc (1:ℝ) 2) (x : ℝ) (hx : x ∈ i.K y) :
    i.back (i.hit (y,x)) = (y,x) :=
  i.exists_back.choose_spec.2 _ ⟨hy,hx⟩

theorem back_labels {z : Plane} (hz : z ∈ i.R) : i.back z ∈ labels i.K := by
  obtain ⟨u,hu,rfl⟩ := hz
  rwa [show i.back (i.hit u) = u from i.exists_back.choose_spec.2 _ hu]

theorem hit_back {z : Plane} (hz : z ∈ i.R) : i.hit (i.back z) = z := by
  obtain ⟨u,hu,rfl⟩ := hz
  rw [show i.back (i.hit u) = u from i.exists_back.choose_spec.2 _ hu]

/-- First integrate a function on the retained label set by its sections. -/
theorem slices {G : Plane → ℝ} (hG : IntegrableOn G (labels i.K)) :
    IntervalIntegrable (fun y => ∫ x in i.K y, G (y,x)) volume (1:ℝ) 2 ∧
    (∫ u in labels i.K, G u) = ∫ y in (1:ℝ)..2, ∫ x in i.K y, G (y,x) := by
  let g := fun y => ∫ x in i.K y, G (y,x)
  let F := (labels i.K).indicator G
  have hF : Integrable F (volume.prod volume) :=
    (integrable_indicator_iff i.labels_meas).mpr hG
  have hs : (fun y => ∫ x, F (y,x)) = (Ioc (1:ℝ) 2).indicator g := by
    funext y
    by_cases hy : y ∈ Ioc (1:ℝ) 2
    · rw [indicator_of_mem hy]
      change _ = ∫ x in i.K y, G (y,x)
      rw [← integral_indicator (i.K_meas y hy)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ i.K y
      · exact (indicator_of_mem (show (y,x) ∈ labels i.K from ⟨hy,hx⟩) G).trans
          (indicator_of_mem hx (fun t => G (y,t))).symm
      · exact (indicator_of_notMem (show (y,x) ∉ labels i.K from fun h => hx h.2) G).trans
          (indicator_of_notMem hx (fun t => G (y,t))).symm
    · rw [indicator_of_notMem hy]
      apply integral_eq_zero_of_ae
      filter_upwards with x
      exact indicator_of_notMem (show (y,x) ∉ labels i.K from fun h => hy h.1) _
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),
      ← integrable_indicator_iff measurableSet_Ioc]
    change Integrable ((Ioc (1:ℝ) 2).indicator g)
    rw [← hs]
    exact hF.integral_prod_left
  · rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator i.labels_meas]
    change (∫ z, F z ∂volume.prod volume) = ∫ y in Ioc (1:ℝ) 2, g y
    rw [integral_prod _ hF,hs,integral_indicator measurableSet_Ioc]

/-- The area formula and Fubini give the exact incoming term. The factor
`d` is extracted only after applying the Jacobian on the retained set. -/
theorem integral (hd : 0 < d) {f : Plane → ℝ} (hf : IntegrableOn f i.R) :
    IntervalIntegrable (fun y => ∫ x in i.K y, GatePair.f y * f (i.hit (y,x))) volume (1:ℝ) 2 ∧
    (∫ z in i.R, f z) =
      d * ∫ y in (1:ℝ)..2, ∫ x in i.K y, GatePair.f y * f (i.hit (y,x)) := by
  let G := fun u : Plane => GatePair.f u.1 * f (i.hit u)
  have he : ∀ u ∈ labels i.K,
      HasFDerivWithinAt i.hit (fderiv ℝ i.hit u) (labels i.K) u :=
    fun u hu => (i.diff _ hu).hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume.prod volume) i.labels_meas he i.inj f).mp hf
  have hj : EqOn (fun u => |(fderiv ℝ i.hit u).det| • f (i.hit u))
      (fun u => d * G u) (labels i.K) := by
    intro u hu
    simp only [smul_eq_mul,i.jac _ hu,G,mul_assoc]
  have hG : IntegrableOn G (labels i.K) := by
    have h : Integrable (fun u => d * G u) (volume.restrict (labels i.K)) :=
      hi.congr_fun hj i.labels_meas
    exact (h.const_mul d⁻¹).congr (Filter.Eventually.of_forall fun u =>
      inv_mul_cancel_left₀ hd.ne' (G u))
  obtain ⟨h₁,h₂⟩ := i.slices hG
  refine ⟨h₁,?_⟩
  calc
    _ = ∫ u in labels i.K, |(fderiv ℝ i.hit u).det| • f (i.hit u) :=
      integral_image_eq_integral_abs_det_fderiv_smul
        (volume.prod volume) i.labels_meas he i.inj f
    _ = ∫ u in labels i.K, d * G u := setIntegral_congr_fun i.labels_meas hj
    _ = _ := by rw [integral_const_mul,h₂]

end Inlet
end LocalizedBoundary.Switched
