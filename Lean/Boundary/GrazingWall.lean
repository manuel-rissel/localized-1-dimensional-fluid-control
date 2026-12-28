module
public import Boundary.GreenCoordinates
public import Boundary.GrazingArc

/-!
# Almost every trajectory meets the wall transversely

Flatten a boundary patch by F and use the inverse chart B to
parametrize the wall. If its defining coordinate has zero derivative
along the field, the field is a multiple of the derivative of this
parametrization. The null image theorem for a single arc applies to
all hitting times at once. Compactness localizes the conclusion.
-/

@[expose] public section
namespace LocalizedBoundary.Switched.Generator
open Spatial Set MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {X : Plane → Plane} {A : ℝ}

/-- A local defining function whose derivative along the velocity is nonzero. -/
def Transverse (Ω : Set Plane) (X : Plane → Plane) (x : Plane) : Prop :=
  ∃ ρ : Plane → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ ρ z < 0) ∧ fderiv ℝ ρ x (X x) ≠ 0

private theorem patch_point (p : Green.Patch Ω) {x : Plane}
    (hx : x ∈ frontier Ω) (hu : x ∈ p.U) :
    (0,(p.F x).2) = p.F x ∧ (∀ᶠ z in 𝓝 x, z ∈ Ω ↔ (p.F z).1 < 0) := by
  have hs : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ (p.F z).1 < 0 := by
    filter_upwards [p.openU.eventually_mem hu] with z hz
    simpa only [p.left hz] using p.sign _ (p.forward hz)
  exact ⟨Prod.ext (Chart.defining_zero p.smoothF.continuous.fst hx hs).symm rfl,hs⟩

private theorem parallel (p : Green.Patch Ω) {x : Plane}
    (hx : x ∈ frontier Ω) (hu : x ∈ p.U) (ht : ¬ Transverse Ω X x) :
    ∃ b : ℝ, X x = b • deriv (fun y => p.B (0,y)) (p.F x).2 := by
  obtain ⟨he,hs⟩ := patch_point p hx hu
  have h0 : fderiv ℝ (fun z => (p.F z).1) x (X x) = 0 := by
    by_contra h
    exact ht ⟨_,p.smoothF.fst,hs,h⟩
  have hF := (p.smoothF.differentiable (by simp) x).hasFDerivAt
  have hB := p.smoothB.differentiable (by simp)
  have hv : (fderiv ℝ p.F x (X x)).1 = 0 := by
    rw [hF.fst.fderiv] at h0
    exact h0
  let b := (fderiv ℝ p.F x (X x)).2
  have hh : fderiv ℝ p.F x (X x) = b • ((0,1) : Plane) := by
    ext <;> simp [hv,b]
  have hide : p.B ∘ p.F =ᶠ[𝓝 x] id := (p.openU.eventually_mem hu).mono fun _ h => p.left h
  have hid := ((hB (p.F x)).hasFDerivAt.comp x hF).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq hide)
  have hinv : fderiv ℝ p.B (p.F x) (fderiv ℝ p.F x (X x)) = X x :=
    DFunLike.congr_fun hid (X x)
  have hline : HasDerivAt (fun t : ℝ => ((0,t) : Plane)) (0,1) (p.F x).2 :=
    (hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _)
  have hd : HasDerivAt (fun y => p.B (0,y)) (fderiv ℝ p.B (0,(p.F x).2) (0,1)) (p.F x).2 :=
    (hB _).hasFDerivAt.comp_hasDerivAt _ hline
  refine ⟨b,?_⟩
  rw [hd.deriv,he]
  rwa [hh,map_smul,eq_comm] at hinv

theorem transverse_ae (g : Generator X A) (dom : Domain Ω Γ) :
    ∀ᵐ x ∂(volume : Measure Plane), x ∉ frontier Ω ∧
      ∀ t : ℝ, g.Φ t x ∈ frontier Ω → Transverse Ω X (g.Φ t x) := by
  let P (s : Set Plane) := ∀ᵐ x ∂(volume : Measure Plane),
    (x ∈ s → x ∉ frontier Ω) ∧
    ∀ t : ℝ, g.Φ t x ∈ s → g.Φ t x ∈ frontier Ω → Transverse Ω X (g.Φ t x)
  suffices P (frontier Ω) by
    filter_upwards [this] with x h using ⟨fun hx => h.1 hx hx, fun t ht => h.2 t ht ht⟩
  have hc : IsCompact (frontier Ω) :=
    dom.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply hc.induction_on (p := P)
  · exact Eventually.of_forall fun _ => by simp
  · intro s r hsub hr
    exact hr.mono fun _ h => ⟨fun hx => h.1 (hsub hx),fun t ht => h.2 t (hsub ht)⟩
  · intro s r hs hr
    exact (hs.and hr).mono fun _ h =>
      ⟨fun hx => Or.elim hx h.1.1 h.2.1,fun t ht => Or.elim ht (h.1.2 t) (h.2.2 t)⟩
  intro z hz
  obtain ⟨p,hp⟩ := Green.wall_patch dom hz
  refine ⟨p.U,mem_nhdsWithin_of_mem_nhds (p.openU.mem_nhds hp),?_⟩
  let ξ := fun y : ℝ => p.B (0,y)
  let J := {y : ℝ | ((0,y) : Plane) ∈ p.V}
  have hξ : ∀ y ∈ J, DifferentiableAt ℝ ξ y := fun y _ =>
    ((p.smoothB.differentiable (by simp)).comp
      ((differentiable_const (0:ℝ)).prodMk differentiable_id)) y
  have hwall : ∀ᵐ x ∂(volume : Measure Plane), x ∉ ξ '' J := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using arc_null hξ
  have hg : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ (fun u : Plane => g.Φ u.1 (ξ u.2)) ''
        {u : Plane | u.2 ∈ J ∧ ∃ b : ℝ, X (ξ u.2) = b • deriv ξ u.2} := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using g.grazing_null hξ
  have hmem (x : Plane) (hx : x ∈ frontier Ω) (hu : x ∈ p.U) :
      (p.F x).2 ∈ J ∧ ξ (p.F x).2 = x := by
    have he := (patch_point p hx hu).1
    change (0,(p.F x).2) ∈ p.V ∧ p.B (0,(p.F x).2) = x
    rw [he]
    exact ⟨p.forward hu,p.left hu⟩
  filter_upwards [hwall,hg] with x h₁ h₂
  refine ⟨fun hu hx => h₁ ⟨_,hmem x hx hu⟩,?_⟩
  intro t hu hx
  by_contra ht
  obtain ⟨hJ,he⟩ := hmem _ hx hu
  obtain ⟨b,hb⟩ := parallel p hx hu ht
  apply h₂
  refine ⟨(-t,(p.F (g.Φ t x)).2),⟨hJ,b,?_⟩,?_⟩
  · rw [he]
    exact hb
  · change g.Φ (-t) (ξ _) = x
    rw [he,← g.add,neg_add_cancel,g.identity]

/-- A countable collection of legs may be read from one terminal point.
Each pullback sends the terminal point to the beginning of a leg and
preserves area. The conclusion excludes contacts at these fixed times. -/
theorem transverse_legs (dom : Domain Ω Γ) {ι : Type*} [Countable ι]
    {Y : ι → Plane → Plane} {M : ι → ℝ} (g : ∀ j, Generator (Y j) (M j))
    (P : ι → Plane → Plane) (hp : ∀ j, MeasurePreserving (P j)) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ j, P j x ∉ frontier Ω ∧
      ∀ t : ℝ, (g j).Φ t (P j x) ∈ frontier Ω → Transverse Ω (Y j) ((g j).Φ t (P j x)) :=
  ae_all_iff.mpr fun j => (hp j).quasiMeasurePreserving.ae ((g j).transverse_ae dom)

end LocalizedBoundary.Switched.Generator
