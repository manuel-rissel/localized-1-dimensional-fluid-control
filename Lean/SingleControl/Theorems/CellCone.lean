module

public import SingleControl.Theorems.CellScaling
public import SingleControl.AppendixWallCell
import Mathlib.Tactic.Ring

/-!
# The cone with the amplitude absorbed into the pulse

The generator sets agree before taking finite nonnegative sums or closing
in the wall norm. This also handles a possible atom of the weighted
pushforward at zero.
-/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory Pulse Cone

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q φ : X → ℝ} {R : ℝ}

/-- Wall generators obtained by varying only the zero-integral pulse shape. -/
def shapeDirections (μ : Measure X) (q φ : X → ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∃ b : ℝ → ℝ, ∃ hb : Shape b, ⇑u =ᵐ[μ] fun x => φ x * hb.M (q x)}

/-- Equality of individual generators, including the zero generator. -/
theorem shapeDirections_eq (μ : Measure X) (q φ : X → ℝ) :
    shapeDirections μ q φ = pulseDirections μ q φ := by
  ext u
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨1,one_pos,b,hb,by simpa only [one_mul] using he⟩
  rintro ⟨A,_,b,hb,he⟩
  refine ⟨_,hb.amplitude A,?_⟩
  filter_upwards [he] with x hx
  rw [hx,hb.amplitude_M]
  ring

theorem shape_closure_eq (μ : Measure X) (q φ : X → ℝ) :
    closure (ClosedCone.sums (shapeDirections μ q φ)) = (boundary μ q φ).carrier := by
  rw [shapeDirections_eq,closure_eq]

/-- A.8 with one pulse shape as the only generator parameter. -/
theorem shape_localizer_cone (hφ : Measurable φ) (hφ₂ : MemLp φ 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) {s : ℝ} (hs : |s| = 1)
    (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x) (hsupp : tsupport F ⊆ Ioi 0) :
    ∃ u ∈ closure (ClosedCone.sums (shapeDirections μ q φ)),
      ⇑u =ᵐ[μ] fun x => -s * φ x * F (s*q x) := by
  rw [shapeDirections_eq]
  exact localizer_cone hφ hφ₂ hq hR hb hs F hc hf hsupp

/-- A.9 in terms of the weighted pushforward and the shape-only generators. -/
theorem shape_exactcone (hφ : Measurable φ) (hφ₂ : MemLp φ 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (u : Lp ℝ 2 μ) :
    u ∈ closure (ClosedCone.sums (shapeDirections μ q φ)) ↔
      ∃ H : Space (weighted μ q φ),
        (∀ᵐ r ∂weighted μ q φ, r * H r ≤ 0 ∧ (r = 0 → H r = 0)) ∧
        ⇑u =ᵐ[μ] fun x => φ x * H (q x) := by
  rw [shapeDirections_eq]
  exact pos_exactcone hφ hφ₂ hq hR hb u

end SingleControl.AppendixWall
