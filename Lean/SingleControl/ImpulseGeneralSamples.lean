module
public import SingleControl.ImpulseGeneralEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Obtaining the pre-jump sampling inequality -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor)
variable {r : Raw dom Y V₀ T γ h B p l G P}

theorem Estimates.radius (e : Estimates r C) (i : ι) : (p i).r ≤ C*h :=
  (r.radius i).trans (mul_le_mul_of_nonneg_right e.width r.schedule.step.le)

theorem Estimates.speed (e : Estimates r C) :
    ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(r.a t • V₀ : H (interior A)) x‖ ≤ C :=
  r.speed.mono fun _ ht => ht.mono fun _ hx => hx.trans e.width

theorem Estimates.localData (e : Estimates r C) (i : ι) :
    LocalData dom (p i) (γ*h) C V₀ (r.σ i) (r.Q i) (remainder p r.Q r.W)
      (r.L i) r.bg (r.flow i) :=
  ⟨r.schedule.first i (Finset.mem_univ _),
    (slot_in_time r.packed i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2,
    (mul_pos r.schedule.gap r.schedule.step).le, r.variation i,(e.radius i).trans e.small,
    r.bg.positive.trans e.width,r.wind,r.signal i,r.support i,(e.budget i).trans e.small,
    r.passive i,r.gradient i,e.packet i,e.speed⟩

structure Sampled (r : Raw dom Y V₀ T γ h B p l G P) (β : ℝ) where
  S : ι → ℝ
  nonneg : ∀ i, 0 ≤ S i
  old : ∀ i, ‖r.old i‖ ≤ S i
  samples : ∀ i, ∀ᵐ t ∂volume.restrict (Flux.times (p i).stop (p i).r), ‖remainder p r.Q r.W t‖ ≤ S i
  sample : ∀ i, h*(1+S i)^2 ≤ β*(h +
    ∫ t in History.pre (begins p) γ h i, ‖remainder p r.Q r.W t‖^2)
  left : ∀ i, Tendsto (remainder p r.Q r.W) (𝓝[<] (p i).stop) (𝓝 (r.old i))

theorem Estimates.sample (e : Estimates r C) (hγ : γ ≤ 1)
    (hD : ResidualCost dom C C D) (hs : Fits γ (quota dom V₀ B C T) D C h) :
    Nonempty (Sampled r (sampleFactor γ (quota dom V₀ B C T))) := by
  have hg := mul_pos r.schedule.gap r.schedule.step
  have ha : 0 ≤ quota dom V₀ B C T := le_max_left _ _
  choose k hk using fun i => (r.segment i).slice (e.localData i)
  choose S hS using fun i => (k i).peak hg.le
  refine ⟨⟨S,fun i => (hS i).1,fun i => ?_,fun i => (hS i).2.2.2,fun i => ?_,fun i => ?_⟩⟩
  · rw [← hk i]
    exact (hS i).2.2.1
  · have hsub := slot_in_time r.packed i
    have hv := hD _ _ (p i).pos ((e.radius i).trans hs.1) _ _ (e.packet i)
      (fun t => r.a t • V₀) (r.bg.control.smul continuous_const).aestronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset hsub e.speed)
      (S i) (hS i).1 _ (Mesh.slice_measurable (k i) hg.le) (hS i).2.2.2
    have ht : quota dom V₀ B C T*span (p i) (γ*h) ≤ 1/16 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ (p i).pos.le (e.radius i) 2)) ha).trans hs.2.2
    have hj := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (e.radius i))
      (sq_nonneg D)).trans hs.2.1
    have he := r.schedule.gap
    exact (k i).sampled hg ht (hS i).2.1 hv hj (inv_nonneg.mpr he.le)
      (by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul])
      (mul_le_of_le_one_left r.schedule.step.le hγ)
  · rw [← hk i]
    exact Mesh.slice_left (k i) hg.le

end SingleControl.ImpulseGeneral
