module
public import SingleControl.AppendixEstimatesStrip

/-! Both estimates for strips in the Euclidean metric of the plane. -/

@[expose] public noncomputable section
namespace SingleControl.AppendixEstimates.Wall
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open PDE.Analysis.Evolution
open scoped Topology Interval InnerProductSpace ENNReal
variable {Ω Γ : Set Plane}
local notation "ν" => volume.restrict Ω


def distance (Ω : Set Plane) (x : Plane) :=
  Metric.infDist (vector x) (vector '' frontier Ω)

theorem distance_le (Ω : Set Plane) (x : Plane) :
    wallDist Ω x ≤ distance Ω x := by
  by_cases h : (frontier Ω).Nonempty
  · apply (Metric.le_infDist (h.image vector)).mpr
    rintro _ ⟨y,hy,rfl⟩
    refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    rw [Prod.dist_eq]
    apply max_le
    · simpa [vector] using PiLp.dist_apply_le (vector x) (vector y) 0
    · simpa [vector] using PiLp.dist_apply_le (vector x) (vector y) 1
  · simp [distance,wallDist,Set.not_nonempty_iff_eq_empty.mp h]

theorem euclidean_strip (dom : Domain Ω Γ) :
    ∃ K C L : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ L ∧
      ∀ q B : ℝ, 0 ≤ q → 0 ≤ B → ∀ z : Scalar Ω, (∀ᵐ x ∂ν, |z x| ≤ B) →
        (∀ᵐ x ∂ν, q < distance Ω x → z x = 0) →
        ∀ᵐ x ∂ν, ‖curlVelocity dom z x‖ ≤ K * q * B ∧
          |stream dom z x| ≤ min (C * B * q^2) (L * B * q * distance Ω x) := by
  obtain ⟨K,hK,hv⟩ := strip dom
  obtain ⟨C,L,hC,hL,hp⟩ := potential dom
  refine ⟨K,C,L,hK,hC,hL,?_⟩
  intro q B hq hB z hz he
  have he' : ∀ᵐ x ∂ν, q < wallDist Ω x → z x = 0 :=
    he.mono fun x h h' => h (h'.trans_le (distance_le Ω x))
  filter_upwards [hv q B hq hB z hz he',hp q B hq hB z hz he'] with x ha hb
  exact ⟨ha,hb.trans (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (distance_le Ω x) (by positivity)))⟩

end SingleControl.AppendixEstimates.Wall
