module

public import Planar.WallData.Multipliers

/-! # Joint continuity and time differentiation of spatial restrictions -/

@[expose] public noncomputable section
namespace Planar.WallData
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Planar.FreeControl
open scoped ENNReal
variable {dom : Domain Ω Γ} {ν T t : ℝ} {F : ℝ → H Ω}
local notation "μΩ" => volume.restrict Ω
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {Q : Type*} [TopologicalSpace Q] {P : Type*} [TopologicalSpace P]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def restrictTo (dom : Domain Ω Γ) {f : Plane → E} (h : Continuous f) :
    C(region dom,E) := ⟨fun x => f x, h.comp continuous_subtype_val⟩

omit [NormedSpace ℝ E] in
theorem joint_restrict (dom : Domain Ω Γ) {f : P → Plane → E}
    (h : ∀ a, Continuous (f a))
    (hf : Continuous (fun z : P × Plane => f z.1 z.2)) :
    Continuous (fun a => restrictTo dom (h a)) := by
  let F : C(P × region dom,E) :=
    ⟨fun z => f z.1 z.2, hf.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  exact F.curry.continuous

def read (dom : Domain Ω Γ) {f : Plane → E} (h : Continuous f) : Lp E 2 μΩ :=
  sample dom 2 (restrictTo dom h)

theorem read_ae (dom : Domain Ω Γ) {f : Plane → E} (h : Continuous f) :
    ⇑(read dom h) =ᵐ[μΩ] f := by
  filter_upwards [sample_ae dom 2 (restrictTo dom h),ae_restrict_mem dom.isOpen.measurableSet]
    with x hx he using hx he

theorem joint_read (dom : Domain Ω Γ) {f : P → Plane → E}
    (h : ∀ a, Continuous (f a))
    (hf : Continuous (fun z : P × Plane => f z.1 z.2)) :
    Continuous (fun a => read dom (h a)) :=
  (sample dom 2).continuous.comp (joint_restrict dom h hf)

omit [NormedSpace ℝ E] in
theorem continuous_slice {f : Q → ℝ → E} (h : Continuous (fun x : Q × ℝ => f x.1 x.2))
    (q : Q) : Continuous (f q) :=
  h.comp (continuous_const.prodMk continuous_id)

omit [NormedSpace ℝ E] in
theorem joint_slice {f : Q → ℝ → Plane → E}
    (h : Continuous (fun x : (Q × ℝ) × Plane => f x.1.1 x.1.2 x.2))
    (q : Q) : Continuous (fun x : ℝ × Plane => f q x.1 x.2) :=
  h.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

theorem read_derivative (dom : Domain Ω Γ) {f g : ℝ → Plane → ℝ}
    (h : ∀ a, Continuous (f a)) (hg : ∀ a, Continuous (g a))
    (hc : Continuous (fun x : ℝ × Plane => g x.1 x.2))
    (hd : ∀ a x, HasDerivAt (fun r => f r x) (g a x) a) (t : ℝ) :
    HasDerivAt (fun r => read dom (h r)) (read dom (hg t)) t := by
  let A := fun r => restrictTo dom (h r)
  let B := fun r => restrictTo dom (hg r)
  have hB : Continuous B := joint_restrict dom hg hc
  have hi (r : ℝ) : IntervalIntegrable B volume 0 r := hB.intervalIntegrable _ _
  have he : A = fun r => A 0 + ∫ s in (0:ℝ)..r, B s := by
    funext r
    ext x
    let L := ContinuousMap.evalCLM ℝ (M := ℝ) x
    have hh : (∫ s in (0:ℝ)..r, L (B s)) = L (A r) - L (A 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => L (A s))
        (fun s _ => hd s x) ((L.continuous.comp hB).intervalIntegrable _ _)
    change L (A r) = L (A 0) + L (∫ s in (0:ℝ)..r, B s)
    rw [← L.intervalIntegral_comp_comm (hi r),hh]
    abel
  have ha : HasDerivAt A (B t) t := by
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hi t)
      hB.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt).const_add _
  exact (sample dom 2).hasFDerivAt.comp_hasDerivAt t ha

end Planar.WallData
