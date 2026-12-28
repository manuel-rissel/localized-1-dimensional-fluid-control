module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.LocalizedVisitingCutoff
public import FlowAnalysis.PhysicalMean
public import FlowAnalysis.RealSmoothSobolev
public import ControlFoundations.HarmonicSpanning

/-!
# Propagating a local test identity over the torus

The flow generators are the Leray projections of actual localized
mean-zero sources. Their signed autonomous flows move each torus point
into the given open set. Pulling a smooth cutoff back along finitely
many of these words yields a smooth partition of unity on the quotient.
Only supports have to be transported by a single generator. The test
identity is then propagated backwards through the word and summed.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointCover

open Set FlowAnalysis TorusFourier LocalTorusForcing RealSmoothSobolev
open ProjectedFlowAccessibility PhysicalMean PeriodicForwardFlow
open SmoothFlowWords (letterAmount flow_letterAmount)
open LocalizedProjectedSpanning (Source)

abbrev Plane := ℝ × ℝ

variable {ω : Set Torus}

abbrev Word (ω : Set Torus) := List (SmoothFlowWords.Letter (Source ω))

def visit (w : Word ω) : Torus ≃ₜ Torus :=
  VisitingLoops.wordHomeomorph (FlowAccessibility.flowGenerators family) w

theorem visit_cons (a : SmoothFlowWords.Letter (Source ω)) (w : Word ω) (q : Torus) :
    visit (a :: w) q = visit w (family a.1.1 (letterAmount a) q) := by
  rw [flow_letterAmount family family_zero family_add]
  rfl

/-- The torus maps of a word have smooth planar lifts, so composition
with a smooth quotient test preserves the required notion of smoothness. -/
theorem smooth_pull (χ : C(Torus,ℝ))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (toTorus p))) (w : Word ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => χ (visit w (toTorus p))) := by
  induction w with
  | nil => exact hχ
  | cons a w ih =>
    let Z := projectedField a.1.1
    let t := letterAmount a
    have hs : ContDiff ℝ (⊤ : ℕ∞) (flow Z t) :=
      (PeriodicFlowJoint.flow_contDiff Z).comp (contDiff_const.prodMk contDiff_id)
    have he (p : Plane) : visit (a :: w) (toTorus p) = visit w (toTorus (flow Z t p)) := by
      rw [visit_cons]
      exact congrArg (visit w) (PeriodicFlowTorus.torusFlow_toTorus Z t p)
    simp only [he]
    exact ih.comp hs

/-- A finite collection of smooth pieces of F. For each piece there is
a word carrying its entire closed support inside the original open set. -/
theorem partition (ho : IsOpen ω) (hne : ω.Nonempty) (F : SmoothField) :
    ∃ S : Finset (Word ω), ∃ piece : Word ω → SmoothField,
      (∀ w, visit w '' tsupport (quotient (piece w) (smooth _) (periodic _)) ⊆ ω) ∧
      ∑ w ∈ S, piece w = F := by
  classical
  obtain ⟨χ,hχ,hs,hpos,O,hO,hOn,_,hone⟩ :=
    LocalizedVisitingCutoff.exists_localized_smooth_cutoff ho hne
  obtain ⟨S,hS⟩ := HarmonicSpanning.visits ho hne O hO hOn
  let D : Torus → ℝ := fun q => ∑ w ∈ S, χ (visit w q)
  have hd (q : Torus) : 0 < D q := by
    obtain ⟨w,hw,hqw⟩ := hS q
    apply Finset.sum_pos' (fun i _ => (hpos (visit i q)).1)
    exact ⟨w,hw,show 0 < χ (visit w q) by rw [hone (visit w q) hqw]; exact zero_lt_one⟩
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => D (toTorus p)) :=
    ContDiff.sum (fun w _ => smooth_pull χ hχ w)
  let weight := fun (w : Word ω) (q : Torus) => χ (visit w q) / D q
  have hw (w : Word ω) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Plane => weight w (toTorus p)) :=
    (smooth_pull χ hχ w).div hD (fun p => (hd _).ne')
  let piece : Word ω → SmoothField := fun w =>
    ⟨fun p => weight w (toTorus p) • (F : Plane → Plane) p, (hw w).smul (smooth F),
      fun p n => by simp only [toTorus_shift,periodic F]⟩
  refine ⟨S,piece,?_,?_⟩
  · intro w
    have hp : tsupport (quotient (piece w) (smooth _) (periodic _)) ⊆
        visit w ⁻¹' tsupport χ := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage (visit w).continuous)
      intro q hq
      obtain ⟨p,rfl⟩ := toTorus_surjective q
      apply subset_tsupport χ
      intro hz
      apply hq
      change (χ (visit w (toTorus p)) / D (toTorus p)) • (F : Plane → Plane) p = 0
      rw [hz,zero_div,zero_smul]
    exact image_subset_iff.mpr (hp.trans (preimage_mono hs))
  · apply Subtype.ext
    funext p
    have hsum : ∑ w ∈ S, weight w (toTorus p) = 1 := by
      unfold weight
      rw [← Finset.sum_div]
      exact div_self (hd _).ne'
    simp only [Submodule.coe_sum,Finset.sum_apply]
    change (∑ w ∈ S, weight w (toTorus p) • (F : Plane → Plane) p) = _
    rw [← Finset.sum_smul,hsum,one_smul]

/-- The one-step assumption needs no choice of a global test propagator
and no continuity with respect to the test being propagated. -/
theorem globalization (ho : IsOpen ω) (hne : ω.Nonempty) (A : SmoothField → Prop)
    (hadd : ∀ F G, A F → A G → A (F+G))
    (hloc : ∀ F : SmoothField, tsupport (quotient F (smooth F) (periodic F)) ⊆ ω → A F)
    (hstep : ∀ (s : Source ω) (t : ℝ) (F : SmoothField), ∃ G : SmoothField,
      tsupport (quotient G (smooth G) (periodic G)) ⊆
        family s t '' tsupport (quotient F (smooth F) (periodic F)) ∧ (A G → A F)) :
    ∀ F : SmoothField, A F := by
  classical
  have hz : A 0 := by
    apply hloc
    have he : quotient (0 : SmoothField) (smooth 0) (periodic 0) = 0 := by
      ext1 q
      obtain ⟨p,rfl⟩ := toTorus_surjective q
      rfl
    rw [he]
    simp
  have hw (w : Word ω) (F : SmoothField)
      (hs : visit w '' tsupport (quotient F (smooth F) (periodic F)) ⊆ ω) : A F := by
    induction w generalizing F with
    | nil =>
      apply hloc
      exact fun q hq => hs ⟨q,hq,rfl⟩
    | cons a w ih =>
      obtain ⟨G,hG,h⟩ := hstep a.1.1 (letterAmount a) F
      apply h
      apply ih
      rintro _ ⟨q,hq,rfl⟩
      obtain ⟨p,hp,rfl⟩ := hG hq
      exact hs ⟨p,hp,visit_cons a w p⟩
  intro F
  obtain ⟨S,piece,hp,he⟩ := partition ho hne F
  rw [← he]
  clear he
  induction S using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | @insert w S h ih =>
    rw [Finset.sum_insert h]
    exact hadd _ _ (hw w _ (hp w)) ih

end ControlFoundations.AdjointCover
