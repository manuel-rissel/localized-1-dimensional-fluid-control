module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.WallCorrection
public import Planar.Linearised.WallDerivativeLift

/-! # The bounded-domain Volterra equation in the Sobolev spaces

We solve in the closure of the unrestricted smooth jets. The zeroth
component is the actual L² solution, hence fixes the whole jet by
weak differentiation. There are no vanishing boundary traces on the
vorticity in this construction.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Wall.Operators
open Set MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Linearised.Wall.Sobolev
open scoped ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {V : ℝ → Plane → Plane} {S : ℝ}
variable (A : Operators dom V S) (hv : ContDiff ℝ ∞ (Function.uncurry V))
local notation "I" => Time S
set_option maxHeartbeats 900000

def higher (m : ℕ) (x : State dom m) (g : C(I,State dom m)) : C(I × I, State dom m) :=
  (A.spatial m).run (A.correction hv m) x g

theorem higher_mild (m : ℕ) (x : State dom m) (g : C(I,State dom m)) (s : I) :
    (A.spatial m).Mild (A.correction hv m) x g s (fun t => A.higher hv m x g (s,t)) :=
  (A.spatial m).equation_A_17 _ x g s

theorem higher_unique (m : ℕ) (x : State dom m) (g : C(I,State dom m)) (s : I) :
    ∃! u, (A.spatial m).Mild (A.correction hv m) x g s u :=
  ⟨_,A.higher_mild hv m x g s,fun _ hu => hu.unique (A.higher_mild hv m x g s)⟩

theorem higher_scalar (m : ℕ) (x : State dom m) (g : C(I,State dom m))
    (f : C(I,Scalar Ω)) (hf : ∀ t, scalar dom m (g t) = f t) (s t : I) :
    scalar dom m (A.higher hv m x g (s,t)) = A.solution (scalar dom m x) f (s,t) :=
  Kernel.map_run (A.spatial m) A.flow.transport (A.correction hv m) A.N (scalar dom m)
    (A.spatial_scalar m) (A.correction_scalar hv m) x _ g f rfl hf s t

/-- The right side contains exactly the source norm between s and t. -/
theorem estimate_Hs (m : ℕ) (x : State dom m) (g : C(I,State dom m)) (s t : I) (hst : s ≤ t) :
    ‖A.higher hv m x g (s,t)‖ ≤
      (Real.exp ((A.spatial m).bound * (A.correction hv m).bound * S) * (A.spatial m).bound) *
        (‖x‖ + ∫ r in (s:ℝ)..(t:ℝ), ‖g (A.flow.transport.clip r)‖) :=
  (A.spatial m).linearized_source_estimate (A.correction hv m) x g s t hst

theorem higher_lower (m n : ℕ) (h : m ≤ n)
    (x : State dom n) (g : C(I,State dom n)) (y : State dom m) (f : C(I,State dom m))
    (hx : scalar dom n x = scalar dom m y) (hg : ∀ t, scalar dom n (g t) = scalar dom m (f t))
    (s t : I) :
    lower dom m n h (A.higher hv n x g (s,t)) = A.higher hv m y f (s,t) := by
  let b : C(I,Scalar Ω) := ⟨fun t => scalar dom m (f t),(scalar dom m).continuous.comp f.continuous⟩
  apply scalar_injective dom m
  rw [scalar_lower,A.higher_scalar hv n x g b hg s t,
    A.higher_scalar hv m y f b (fun _ => rfl) s t,hx]

include hv in
/-- Physical all-order estimate for a scalar path known by its weak
derivatives. A single continuous lift fixes every derivative of the solution. -/
theorem solution_Hs (m : ℕ) (x : State dom m) (g : C(I,State dom m))
    (f : C(I,Scalar Ω)) (hf : ∀ t, scalar dom m (g t) = f t) :
    ∃! z : C(I × I,State dom m), ∀ p, scalar dom m (z p) = A.solution (scalar dom m x) f p := by
  refine ⟨A.higher hv m x g, fun p => A.higher_scalar hv m x g f hf p.1 p.2,?_⟩
  intro z hz
  exact ContinuousMap.ext fun p => scalar_injective dom m
    ((hz p).trans (A.higher_scalar hv m x g f hf p.1 p.2).symm)

end Planar.Linearised.Wall.Operators
