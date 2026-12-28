module
public import SingleControl.PulseCoordinatesPaths

/-! # Cell drifts as L² paths in their fixed spatial span -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseData.Coordinates
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral (Cells meanPulse)
open SingleControl.Pulse (Slot)
open scoped Topology

variable {Ω : Set Plane} {T h : ℝ} {κ : Type} [Fintype κ] {m : ℕ}
  {p : κ × Fin m → Slot} {η : Type} [Fintype η]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_mem (c : Cells T h p) (u : κ × Fin m → ℝ) :
    MemLp (weight c u) 2 (time T) := by
  have h (i : κ × Fin m) : MemLp ((c.interval i.1).indicator (fun _ => u i)) 2 (time T) := by
    have hi : MeasurableSet (c.interval i.1) := measurableSet_Ioc
    exact (memLp_const (μ := time T) (p := 2) (u i)).indicator hi
  exact memLp_finsetSum Finset.univ
    (f := fun i : κ × Fin m => (c.interval i.1).indicator (fun _ => u i))
    (fun i _ => h i)

theorem weight_smul_mem (c : Cells T h p) (u : κ × Fin m → ℝ) (z : E) :
    MemLp (fun t => weight c u t • z) 2 (time T) :=
  (ContinuousLinearMap.toSpanSingleton ℝ z).comp_memLp' (weight_mem c u)

theorem drift_mem (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) :
    MemLp (drift c σ y e w) 2 (time T) :=
  (weight_smul_mem c (meanPulse p σ h) y).add (memLp_finsetSum Finset.univ
    (f := fun j t => weight c (w j) t • e j) (fun j _ => weight_smul_mem c (w j) (e j)))

def velocity (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) : Lp E 2 (time T) :=
  (drift_mem c σ y e w).toLp _

theorem first (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (y : E) (e : η → E) (w : η → κ × Fin m → ℝ) :
    ∀ᵐ t ∂time T, velocity c σ y e w t = drift c σ y e w t :=
  (drift_mem c σ y e w).coeFn_toLp

theorem drift_value (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (Y : H Ω) (Z : η → H Ω) (w : η → κ × Fin m → ℝ) (t : ℝ) :
    (space Y Z).subtype (drift c σ (normal Y Z) (generator Y Z) w t) =
      drift c σ Y Z w t := by
  simp only [drift,map_add,map_sum,map_smul,normal_value,generator_value]

theorem velocity_paths (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ)
    (Y : H Ω) (Z : η → H Ω) (w : η → κ × Fin m → ℝ) :
    paths (space Y Z) T (velocity c σ (normal Y Z) (generator Y Z) w) =
      velocity c σ Y Z w := by
  apply Lp.ext
  filter_upwards [paths_ae (velocity c σ (normal Y Z) (generator Y Z) w),
    first c σ (normal Y Z) (generator Y Z) w,first c σ Y Z w] with t ht h₁ h₂
  rw [ht,h₁,h₂,drift_value]

section Sequence
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {P : ∀ n, ι n × Fin m → Slot}
    {a : ℕ → ℝ} {z : Lp (H Ω) 2 (time T)}

/-- Convergence of the actual cell averages in ambient L² suffices.
The proof constructs the limiting path in the span. -/
theorem velocity_limit (c : ∀ n, Cells T (a n) (P n))
    (σ : ∀ n, ι n × Fin m → ℝ → ℝ) (Y : H Ω) (Z : η → H Ω)
    (w : ∀ n, η → ι n × Fin m → ℝ)
    (hl : Tendsto (fun n => velocity (c n) (σ n) Y Z (w n)) atTop (𝓝 z)) :
    ∃ u : Lp (space Y Z) 2 (time T), paths (space Y Z) T u = z ∧
      Tendsto (fun n => velocity (c n) (σ n) (normal Y Z) (generator Y Z) (w n)) atTop (𝓝 u) := by
  apply lift_limit
  simpa only [velocity_paths] using hl

end Sequence

end SingleControl.ImpulseData.Coordinates
