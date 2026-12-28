module

public import Planar.Multiple.Advance

/-! # The common direction space of a finite family -/

@[expose] public noncomputable section
namespace Planar.Interior.Multiple
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {ν T : ℝ} {F : ℝ → H Ω} {x : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {K : Type} [MetricSpace K] {ι : Type} [Fintype ι]
  {w : ι → X Ω} {y : X Ω} {α : K → ι → ℝ → ℝ}
set_option maxHeartbeats 1500000

/-- Common directions for all strong restarts. Each individual membership
permits a different sequence of smooth realizing controls. -/
def universal (w : ι → X Ω) : Submodule ℝ (X Ω) where
  carrier := {v | ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ F : ℝ → H Ω,
    MemLp F 2 (volume.restrict (Icc 0 T)) →
    ∀ (K : Type) [MetricSpace K] [CompactSpace K], ∀ y : C(K,X Ω), v ∈ directions (family K ν T y F w)}
  zero_mem' := fun _ _ _ _ _ _ _ _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy ν T hν hT F hf K _ _ y =>
    Submodule.add_mem _ (hx ν T hν hT F hf K y) (hy ν T hν hT F hf K y)
  smul_mem' := fun r _ hv ν T hν hT F hf K _ _ y =>
    Submodule.smul_mem _ r (hv ν T hν hT F hf K y)

theorem universal_le {K : Type} [MetricSpace K] [CompactSpace K]
    (hν : 0 < ν) (hT : 0 < T) (y : C(K,X Ω)) (hf : MemLp F 2 τ) :
    universal w ≤ directions (family K ν T y F w) :=
  fun _ h => h ν T hν hT F hf K y

theorem universal_closed (w : ι → X Ω) : IsClosed (universal w : Set (X Ω)) := by
  apply isClosed_of_closure_subset
  intro z hz ν T hν hT F hf K _ _ y
  exact closure_minimal (s := (universal w : Set (X Ω)))
    (t := (directions (family K ν T y F w) : Set (X Ω)))
    (fun _ h => universal_le hν hT y hf h) (directions_closed _) hz

theorem universal_mem (j : ι) (dom : Domain Ω Γ) (hw : curl Ω (w j) ∈ TestSpace Ω) :
    w j ∈ universal w := fun _ _ hν hT _ hf _ _ _ y => available j dom hν hT hf hw y

end Planar.Interior.Multiple
