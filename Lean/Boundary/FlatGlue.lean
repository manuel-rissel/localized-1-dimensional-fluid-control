module
public import Boundary.Spatial
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Matching derivatives on the two half-planes

On each open half-plane the derivative extends continuously to the
closed half-plane. The two derivatives there agree on the line, so
the derivative on their union is the same continuous linear map.
-/
@[expose] public section
namespace LocalizedBoundary.Seeley
open Set Filter Spatial
open scoped Topology

theorem across_line {f : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}
    (hf : Continuous f) (hd : Continuous D)
    (h : ∀ x : Plane, x.1 ≠ 0 → HasFDerivAt f (D x) x) :
    ∀ x, HasFDerivAt f (D x) x := by
  intro x
  have side (U : Set Plane) (hc : Convex ℝ U) (ho : IsOpen U)
      (hs : ∀ y ∈ U, y.1 ≠ 0) : HasFDerivWithinAt f (D x) (closure U) x := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (h y (hs y hy)).differentiableAt.differentiableWithinAt) hc ho
      (fun _ _ => hf.continuousWithinAt)
    exact (hd.continuousWithinAt (x := x) (s := U)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun y hy => (h y (hs y hy)).fderiv.symm)
  have hl := side (Iio 0 ×ˢ univ) ((convex_Iio _).prod convex_univ)
    (isOpen_Iio.prod isOpen_univ) (fun _ hy => ne_of_lt hy.1)
  have hr := side (Ioi 0 ×ˢ univ) ((convex_Ioi _).prod convex_univ)
    (isOpen_Ioi.prod isOpen_univ) (fun _ hy => ne_of_gt hy.1)
  have he : closure (Iio (0:ℝ) ×ˢ (univ : Set ℝ)) ∪ closure (Ioi 0 ×ˢ univ) = univ := by
    rw [closure_prod_eq, closure_prod_eq, closure_Iio, closure_Ioi, closure_univ]
    ext y
    simp [le_total]
  simpa only [he,hasFDerivWithinAt_univ] using hl.union hr

end LocalizedBoundary.Seeley
