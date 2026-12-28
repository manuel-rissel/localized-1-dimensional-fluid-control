module

public import Planar.Linearised.WallBoundsEmbed
public import Planar.Linearised.WallDerivativeSpace

/-! # Smooth curves in all spatial norms

A coherent family of Sobolev-valued lifts has a single smooth spatial
representative at every time. The representative is arbitrary outside
the closed fluid region. The time and space derivatives each define
another coherent family.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Sobolev
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane} (dom : Domain Ω Γ)
local notation "μΩ" => volume.restrict Ω
set_option maxHeartbeats 650000

def SmoothCurve (S : ℝ) (u : ℝ → Smooth) : Prop :=
  ∀ m, ContDiffOn ℝ ∞ (fun t => ofSmooth dom m (u t)) (Icc 0 S)

variable {S : ℝ}

theorem smooth_curve (w : ℝ → Scalar Ω)
    (hw : ∀ m, ∃ v : ℝ → State dom m, ContDiffOn ℝ ∞ v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, scalar dom m (v t) = w t) :
    ∃ u : ℝ → Smooth, SmoothCurve dom S u ∧ ∀ t ∈ Icc 0 S, ⇑(w t) =ᵐ[μΩ] (u t).val := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 S) (m : ℕ) : ∃ v : State dom m, scalar dom m v = w t := by
    obtain ⟨v,_,hv⟩ := hw m
    exact ⟨v t,hv t ht⟩
  choose! u hu using fun t ht => smooth_representative dom (w t) (hm t ht)
  refine ⟨u,fun m => ?_,hu⟩
  obtain ⟨v,hv,he⟩ := hw m
  apply hv.congr
  intro t ht
  apply scalar_injective dom m
  rw [he t ht]
  exact Lp.ext ((scalar_ae dom m (u t)).trans (hu t ht).symm)

variable {dom} {u : ℝ → Smooth}

theorem SmoothCurve.partial (h : SmoothCurve dom S u) (e : Plane) :
    SmoothCurve dom S (fun t => differentiate e (u t)) := by
  intro m
  apply ((partialD dom m e).contDiff.comp_contDiffOn (h (m+1))).congr
  exact fun t _ => (partialD_smooth dom m e (u t)).symm

theorem SmoothCurve.time (h : SmoothCurve dom S u) (hS : 0 < S) :
    ∃ v : ℝ → Smooth, SmoothCurve dom S v ∧
      ∀ t ∈ Icc 0 S, ∀ m, HasDerivWithinAt (fun r => ofSmooth dom m (u r))
        (ofSmooth dom m (v t)) (Icc 0 S) t := by
  let D (m : ℕ) := derivWithin (fun t => ofSmooth dom m (u t)) (Icc 0 S)
  have hd (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => ofSmooth dom m (u r)) (D m t) (Icc 0 S) t :=
    ((h m).differentiableOn (by simp) t ht).hasDerivWithinAt
  let w := fun t => scalar dom 0 (D 0 t)
  have he (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) : scalar dom m (D m t) = w t := by
    have heq (r : ℝ) :
        scalar dom 0 (ofSmooth dom 0 (u r)) = scalar dom m (ofSmooth dom m (u r)) :=
      Lp.ext ((scalar_ae dom 0 (u r)).trans (scalar_ae dom m (u r)).symm)
    exact (uniqueDiffOn_Icc hS t ht).eq_deriv _
      ((scalar dom m).hasFDerivAt.comp_hasDerivWithinAt t (hd m t ht))
      (((scalar dom 0).hasFDerivAt.comp_hasDerivWithinAt t (hd 0 t ht)).congr
        (fun r _ => (heq r).symm) (heq t).symm)
  obtain ⟨v,hv,heq⟩ := smooth_curve dom w (fun m =>
    ⟨D m,(h m).derivWithin (uniqueDiffOn_Icc hS) (by simp),he m⟩)
  refine ⟨v,hv,fun t ht m => ?_⟩
  have hh : ofSmooth dom m (v t) = D m t := by
    apply scalar_injective dom m
    rw [he m t ht]
    exact Lp.ext ((scalar_ae dom m _).trans (heq t ht).symm)
  rw [hh]
  exact hd m t ht

def curveValue (u : ℝ → Smooth) (p : ℝ × Plane) : ℝ := (u p.1).val p.2

theorem SmoothCurve.continuous (h : SmoothCurve dom S u) :
    ContinuousOn (curveValue u) (Icc 0 S ×ˢ closure Ω) := by
  let I := Icc 0 S ×ˢ closure Ω
  let x : I → WallData.region dom := fun p => ⟨p.val.2,p.property.2⟩
  have hx : Continuous x := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hg := ((values dom).contDiff.comp_contDiffOn (h 2)).continuousOn
  have ht : Continuous (fun p : I => values dom (ofSmooth dom 2 (u p.val.1))) :=
    hg.comp_continuous (continuous_fst.comp continuous_subtype_val) (fun p => p.property.1)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (ht.eval hx).congr
  intro p
  rw [values_smooth]
  rfl

end Planar.Linearised.Wall.Sobolev
