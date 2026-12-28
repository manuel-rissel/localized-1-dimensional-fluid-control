module

public import SingleControl.PulseDiscard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area-preserving motion and zero extension

The image and surviving set are specified explicitly. The relation
between old and moved states holds almost everywhere, so it makes
sense for equivalence classes of square-integrable vorticities.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.Motion
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {h : ℝ} {q : Plane → ℝ} {Ω S D : Set Plane} {F : Plane → Plane}
  {z w : Scalar Ω}

structure Step (Ω S D : Set Plane) (F : Plane → Plane) (h : ℝ) : Prop where
  survivors : S ⊆ Ω
  target : D ⊆ Ω
  measurable : MeasurableSet S
  area : MeasurePreserving F (volume.restrict S) (volume.restrict D)
  small : ∀ x ∈ S, dist x (F x) ≤ h

structure Moves (S D : Set Plane) (F : Plane → Plane) (z w : Scalar Ω) : Prop where
  transported : ∀ᵐ x ∂volume.restrict S, w (F x) = z x
  discarded : ∀ᵐ y ∂volume.restrict Ω, y ∉ D → w y = 0

def testShift (S : Set Plane) (F : Plane → Plane) (q : Plane → ℝ) :=
  S.indicator (q ∘ F) - q

namespace Step
variable (p : Step Ω S D F h)
include p

lemma comp (g : Plane → ℝ) (hg : IntegrableOn g D) :
    (∫ y in D, g y) = ∫ x in S, g (F x) := by
  have hm : AEStronglyMeasurable g (Measure.map F (volume.restrict S)) := by
    rw [p.area.map_eq]; exact hg.aestronglyMeasurable
  rw [← integral_map p.area.aemeasurable hm,p.area.map_eq]

lemma supported {g : Plane → ℝ} (hg : ∀ᵐ y ∂volume.restrict Ω, y ∉ D → g y = 0) :
    (∫ y in Ω, g y) = ∫ y in D, g y := by
  have he := setIntegral_eq_integral_of_ae_compl_eq_zero (s := D) hg
  rw [Measure.restrict_restrict_of_subset p.target] at he
  exact he.symm

theorem contraction (m : Moves S D F z w) : ‖w‖ ≤ ‖z‖ := by
  have hi : IntegrableOn (fun y => w y^2) Ω :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hj : IntegrableOn (fun y => z y^2) Ω :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Lp.norm_sq_eq_integral_sq,Lp.norm_sq_eq_integral_sq,
    p.supported (g := fun y => w y^2) (m.discarded.mono (fun _ hy hd => by simp [hy hd])),
    p.comp _ (hi.mono_set p.target)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (setIntegral_mono_set hj
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ => @p.survivors _))
  filter_upwards [m.transported] with x hx
  rw [hx]

lemma indicator_mem (hq : MemLp q 2 (volume.restrict Ω)) :
    MemLp (S.indicator (q ∘ F)) 2 (volume.restrict Ω) := by
  rw [memLp_indicator_iff_restrict p.measurable,Measure.restrict_restrict_of_subset p.survivors]
  exact (hq.mono_measure (Measure.restrict_mono_set volume p.target)).comp_measurePreserving p.area

lemma test_mem (hq : MemLp q 2 (volume.restrict Ω)) :
    MemLp (testShift S F q) 2 (volume.restrict Ω) := (p.indicator_mem hq).sub hq

theorem adjoint (m : Moves S D F z w) (hq : MemLp q 2 (volume.restrict Ω)) :
    (∫ y in Ω, q y * w y) = ∫ x in Ω, S.indicator (q ∘ F) x * z x := by
  have hi : IntegrableOn (fun y => q y*w y) Ω := hq.integrable_mul (Lp.memLp w)
  have he : (fun x => S.indicator (q ∘ F) x*z x) =
      S.indicator (fun x => q (F x)*z x) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [p.supported (g := fun y => q y*w y) (m.discarded.mono (fun _ hy hd => by simp [hy hd])),
    p.comp _ (hi.mono_set p.target),he,setIntegral_indicator p.measurable,
    inter_eq_self_of_subset_right p.survivors]
  exact integral_congr_ae (m.transported.mono (fun _ hx => by simp only [hx]))

theorem dual (m : Moves S D F z w) {v : Scalar Ω}
    (hr : q =ᵐ[volume.restrict Ω] ⇑v) :
    ⟪v,w-z⟫_ℝ = ∫ x in Ω, testShift S F q x * z x := by
  have hq : MemLp q 2 (volume.restrict Ω) := (Lp.memLp v).ae_eq hr.symm
  have hi : IntegrableOn (fun x => S.indicator (q ∘ F) x * z x) Ω :=
    (p.indicator_mem hq).integrable_mul (Lp.memLp z)
  have hj : IntegrableOn (fun x => q x*z x) Ω := hq.integrable_mul (Lp.memLp z)
  have he (u : Scalar Ω) : ⟪v,u⟫_ℝ = ∫ x in Ω, q x*u x := by
    rw [L2.inner_def]
    exact integral_congr_ae (hr.mono (fun _ hx => by simp [hx,mul_comm]))
  rw [inner_sub_right,he,he,p.adjoint m hq,← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [testShift,Pi.sub_apply,sub_mul]

end Step
end SingleControl.Pulse.Cartesian.Motion
