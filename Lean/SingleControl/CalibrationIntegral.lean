module
public import SingleControl.CalibrationPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integral estimates for transported tests in the collar and core -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

variable {θ : ℝ} {p : Preparation b} {g : Geometry q δ B} {v : Field}

variable {κ k M : ℝ} {H V : ℝ → ℝ}

open SingleControl.Pulse.Cartesian
open LocalizedBoundary.Spatial (Plane)
variable {A E S : Set Plane} {F : Plane → Plane} {f : Frame L} {ξ : Plane → ℝ}

variable {Y : Plane → Plane} {W : Flow}

variable (P : Packet f A E δ Y p B K θ ℓ ρ e u a W)

theorem Moves.bounded (m : Moves A S F ℓ M) (hA : IsCompact A) (hξ : Continuous ξ) :
    ∃ R ≥ 0, ∀ x, |pull S F ξ x| ≤ R := by
  obtain ⟨R,hR⟩ := hA.exists_bound_of_continuousOn hξ.continuousOn
  refine ⟨max 0 R,le_max_left _ _,fun x => ?_⟩
  unfold pull
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact (hR _ (interior_subset (m.stays hx))).trans (le_max_right _ _)
  rw [indicator_of_notMem hx,abs_zero]
  exact le_max_left _ _

theorem Moves.measured (m : Moves A S F ℓ M) (hξ : Continuous ξ) :
    Measurable (pull S F ξ) :=
  (hξ.measurable.comp m.map).indicator m.region

include P

theorem Packet.integrable (m : Moves A S F ℓ M) (hξ : Continuous ξ) :
    IntegrableOn (fun x => pull S F ξ x * W e x) A := by
  obtain ⟨R,_,hr⟩ := m.bounded P.tube.compact hξ
  have hc := (P.at_end.integrableOn_compact (μ := volume) P.tube.compact)
  exact hc.bdd_mul (m.measured hξ).aestronglyMeasurable
    (Eventually.of_forall fun x => hr x)

theorem Packet.inner {G : ℝ → ℝ} (s : ℝ) (hG : Measurable G)
    (hR : ∀ d ∈ Ioo (0:ℝ) δ, |G d| ≤ R) :
    IntegrableOn (fun d => f.J s d * G d * W e (f.chart s d)) (Ioo (0:ℝ) δ) := by
  have hc : ContinuousOn (fun d => f.J s d*W e (f.chart s d)) (Icc (0:ℝ) δ) := by
    refine (show Continuous (f.J s) by unfold Frame.J; fun_prop).continuousOn.mul ?_
    exact P.at_end.comp (show Continuous (f.chart s) by unfold Frame.chart; fun_prop).continuousOn
      (fun d hd => P.tube.chart_mem s ⟨hd.1,hd.2.trans (by linarith [P.tube.depth])⟩)
  have hx := ((hc.integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioo_subset_Icc_self).bdd_mul hG.aestronglyMeasurable (c := R) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd using hR d hd)
  exact hx.congr (Eventually.of_forall fun d => by ring)

theorem Packet.moment_inner (m : Moves A S F ℓ M) (s : ℝ) :
    IntegrableOn (fun d => f.J s d * projected f S F s d * W e (f.chart s d))
      (Ioo (0:ℝ) δ) := by
  have hM := zero_le_one.trans m.one
  exact P.inner s (projected_measurable m f s) (R := 2*M*(ℓ+δ))
    (fun d hd => (m.growth f P.windows.width s hd.1.le).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd.2.le) (by positivity)))

theorem Packet.test_inner (m : Moves A S F ℓ M) (hξ : Continuous ξ) (s : ℝ) :
    IntegrableOn (fun d => f.J s d * (pull S F ξ (f.chart s d) * W e (f.chart s d)))
      (Ioo (0:ℝ) δ) := by
  obtain ⟨R,_,hR⟩ := m.bounded P.tube.compact hξ
  have hm : Measurable (fun d => pull S F ξ (f.chart s d)) :=
    (m.measured hξ).comp (show Continuous (f.chart s) by unfold Frame.chart; fun_prop).measurable
  exact (P.inner s hm (fun d _ => hR _)).congr (Eventually.of_forall fun d => mul_assoc _ _ _)

theorem Packet.tested_integrable (m : Moves A S F ℓ M) (hξ : Continuous ξ) :
    IntegrableOn (tested f S F W δ e ξ) (Ico (0:ℝ) L) := by
  let g := fun x => pull S F ξ x * W e x
  have hx := P.integrable m hξ
  have hs : MeasurableSet (strip L δ) := measurableSet_Ico.prod measurableSet_Ioo
  have hsub : f.map '' strip L δ ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [P.tube.part]
    exact subset_union_left
  let r := fun x => |(fderiv ℝ f.map x).det| • g (f.map x)
  have hi : IntegrableOn r (strip L δ) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
      (fun x _ => (f.diff x).hasFDerivAt.hasFDerivWithinAt) P.tube.injective g).mp (hx.mono_set hsub)
  unfold IntegrableOn strip at hi
  rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at hi
  refine hi.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
  refine setIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
  have hj := P.tube.regular s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  have he : (fderiv ℝ f.map (s,d)).det = f.J s d := f.jacobian s d
  simp only [r,he,abs_of_pos hj,smul_eq_mul]
  rfl

theorem Packet.split (m : Moves A S F ℓ M) (hξ : Continuous ξ) :
    (∫ x in interior A, pull S F ξ x * W e x) =
      (∫ s in Ico (0:ℝ) L, tested f S F W δ e ξ s) +
      (∫ x in E, pull S F ξ x * W e x) := by
  have hsub : f.map '' strip L δ ⊆ A := by
    refine Subset.trans ?_ (interior_subset (s := A))
    rw [P.tube.part]
    exact subset_union_left
  have hi := P.integrable m hξ
  rw [P.tube.part,setIntegral_union P.tube.disjoint P.tube.core.measurableSet
    (hi.mono_set hsub) (hi.mono_set P.tube.core_subset),P.tube.volume_formula _ hi]
  rfl

end SingleControl.Calibration
