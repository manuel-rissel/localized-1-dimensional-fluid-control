module
public import SingleControl.AppendixWallEnergy
public import SingleControl.CalibrationFunctional
public import SingleControl.ConeHeatProgram
public import SingleControl.AppendixWallCell

/-! # Arbitrary square-integrable corrections along the entire wall -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ E : Set Plane} {T b N K L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {g : S → ℝ → Plane → ℝ} {s : Switched.Stream}
  {h : Background (interior A) b T a g} {dom : Domain (interior A) Γ}
  {F : S → Lp (H (interior A)) 2 (time T)} {w : S → Scalar (interior A)}
  {v : H1 (interior A)} {I : S → Inputs (interior A) T}
  {l : VelocityInterpolation (interior A) K} {f : Frame L} {tube : Tube f A E δ}
  {m n : ℕ} {P : Type} [TopologicalSpace P] {φ Q : ℝ → ℝ} {q : Switched.Stream}
  {B : Program P m} {π : S → P} {r ε : ℝ} {hr : 0 < r} {Z : S → X (interior A)}
  {M : Scalar (interior A) →L[ℝ] H (interior A)}

abbrev Correction (L T : ℝ) := Lp (Calibration.Wall L) 2 (time T)

def oneCorrection (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    Calibration.Wall L →L[ℝ] X (interior A) →L[ℝ] ℝ :=
  let p : (Scalar (interior A) →L[ℝ] ℝ) →L[ℝ] X (interior A) →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ (curl (interior A))
  p.comp (Calibration.wallLoad tube dom)

def correction (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (T : ℝ) :
    Correction L T →L[ℝ] Load (interior A) T :=
  (oneCorrection tube dom).compLpL 2 (time T)

private theorem sample_ae {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (p : E →L[ℝ] G) (D : Lp E 2 (time T)) :
    ∀ᵐ t ∂time T, p.compLpL 2 (time T) D t = p (D t) := p.coeFn_compLpL D

theorem correction_ae (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (D : Correction L T) :
    ∀ᵐ t ∂time T, ∀ w, correction tube dom T D t w =
      Calibration.wallLoad tube dom (D t) (curl (interior A) w) := by
  filter_upwards [sample_ae (E := Calibration.Wall L) (G := X (interior A) →L[ℝ] ℝ)
    (oneCorrection tube dom) D] with t ht
  intro w
  unfold correction
  exact congrArg (fun Z : X (interior A) →L[ℝ] ℝ => Z w) ht

private theorem late {E : Type} [NormedAddCommGroup E] (D : Lp E 2 (time T))
    (hb : 0 ≤ b) (hy : y < b) (x : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc b T), Cone.Passive.cut x y D t = 0 := by
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hs (Cone.Passive.cut_ae x y D)] with t hm hg
  rw [hg,indicator_of_notMem (fun h : t ∈ Ioc x y => (hy.trans_le hm.1).not_ge h.2)]

private theorem free_plus {Ω : Set Plane} {i : Inputs Ω T} (hi : i.Admissible b N)
    (hb : 0 ≤ b) {G : Load Ω T} (hg : ∀ᵐ t ∂volume.restrict (Icc b T), G t = 0)
    (z : V Ω T) : BodyOnly b (i.F + G + i.B z) i.body := by
  rw [add_right_comm]
  filter_upwards [hi.free z,hg,ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_left hb) (Lp.coeFn_add (i.F + i.B z) G)] with t ht hh he
  rw [he,Pi.add_apply,ht,hh,add_zero]

private theorem correction_zero (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    {D : Correction L T} (hb : 0 ≤ b) (h : ∀ᵐ t ∂volume.restrict (Icc b T), D t = 0) :
    ∀ᵐ t ∂volume.restrict (Icc b T), correction tube dom T D t = 0 := by
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [h,ae_restrict_of_ae_restrict_of_subset hs (correction_ae tube dom D)] with t ht he
  refine ContinuousLinearMap.ext fun w => (he w).trans ?_
  rw [ht,map_zero]
  rfl

theorem correction_free {i : Inputs (interior A) T} (hi : i.Admissible b N)
    (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (D : Correction L T)
    (hb : 0 ≤ b) (hy : y < b) (x : ℝ) (z : V (interior A) T) :
    BodyOnly b (i.F + correction tube dom T (Cone.Passive.cut x y D) + i.B z) i.body :=
  free_plus hi hb (G := correction tube dom T (Cone.Passive.cut x y D))
    (correction_zero tube dom (D := Cone.Passive.cut x y D) hb
      (late (E := Calibration.Wall L) D hb hy x)) z

end SingleControl.AppendixWall
