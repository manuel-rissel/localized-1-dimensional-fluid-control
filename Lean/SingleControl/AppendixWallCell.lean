module
public import SingleControl.PulseSign
public import SingleControl.ConeDirections

/-! # The half-line moment, its parameter derivatives and the exact cone -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Cone
variable {b : ℝ → ℝ}

/-- Cancellation is needed only for the zero value and the sign rule.
The derivative estimates hold for arbitrary smooth unit pulse shapes. -/
theorem cell_sign (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 1) :
    ∃ c : ∀ r, Cell b r,
    ContDiff ℝ ∞ (fun r => (c r).moment) ∧
    (primitive b 1 = 0 → (c 0).moment = 0 ∧
      (b ≠ 0 → ∀ r : ℝ, r ≠ 0 → r * (c r).moment < 0)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      ContDiff ℝ ∞ (fun r => (c r).H t z) ∧
      ContDiff ℝ ∞ (fun r => (c r).Hz t z)) ∧
    (∀ n : ℕ, ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℝ, 0 ≤ z →
      |iteratedDeriv n (fun q => (c q).H t z) r| ≤ C * Real.exp (-z) ∧
      |iteratedDeriv n (fun q => (c q).Hz t z) r| ≤ C * Real.exp (-z)) := by
  let c (r : ℝ) := Classical.choice (Cell.exists hb hs r)
  refine ⟨c,Cell.smooth_moment c hb,?_,fun t ht z hz => Cell.smooth_parameter c hb ht hz,
    fun n _ hR => Cell.parameter_derivatives c hb n hR⟩
  intro hz
  have h : Shape b := ⟨hb,hs,hz⟩
  exact ⟨(c 0).moment_zero h,fun hn r hr => (c r).moment_sign h hn hr⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q φ : X → ℝ} {R : ℝ}

/-- Finite positive sums of the actual scalar moments, with no choice of a
family of cell solutions included in the definition of a direction. -/
def pulseDirections (μ : Measure X) (q φ : X → ℝ) : Set (Lp ℝ 2 μ) :=
  {u | ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ → ℝ, ∃ hb : Shape b,
    ⇑u =ᵐ[μ] fun x => A * φ x * hb.M (A * q x)}

theorem directions_eq (μ : Measure X) (q φ : X → ℝ) :
    pulseDirections μ q φ = generators μ q φ := by
  ext u
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    exact ⟨a,ha,b,hb,hb.cells,he⟩
  rintro ⟨a,ha,b,hb,c,he⟩
  refine ⟨a,ha,b,hb,?_⟩
  filter_upwards [he] with x hx
  rw [hx,hb.moment_eq]

theorem closure_eq (μ : Measure X) (q φ : X → ℝ) :
    closure (ClosedCone.sums (pulseDirections μ q φ)) = (boundary μ q φ).carrier := by
  rw [directions_eq,boundary,ClosedCone.generated_eq]

theorem localizer_cone (hφ : Measurable φ) (hφ₂ : MemLp φ 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) {s : ℝ} (hs : |s| = 1)
    (F : ℝ → ℝ) (hc : Continuous F) (hf : ∀ x, 0 ≤ F x) (hsupp : tsupport F ⊆ Ioi 0) :
    ∃ u ∈ closure (ClosedCone.sums (pulseDirections μ q φ)),
      ⇑u =ᵐ[μ] fun x => -s * φ x * F (s*q x) := by
  rw [closure_eq]
  obtain ⟨u,hu,he⟩ := ray hφ hφ₂ hq hR hb hs F hc hf hsupp
  refine ⟨u,hu,?_⟩
  filter_upwards [he] with x hx
  rw [hx]
  ring

theorem pos_exactcone (hφ : Measurable φ) (hφ₂ : MemLp φ 2 μ) (hq : Measurable q)
    (hR : 0 ≤ R) (hb : ∀ᵐ x ∂μ, |q x| ≤ R) (u : Lp ℝ 2 μ) :
    u ∈ closure (ClosedCone.sums (pulseDirections μ q φ)) ↔
      ∃ H : Space (weighted μ q φ),
        (∀ᵐ r ∂weighted μ q φ, r * H r ≤ 0 ∧ (r = 0 → H r = 0)) ∧
        ⇑u =ᵐ[μ] fun x => φ x * H (q x) := by
  rw [closure_eq]
  exact Cone.mem_iff hφ hφ₂ hq hR hb u

end SingleControl.AppendixWall
