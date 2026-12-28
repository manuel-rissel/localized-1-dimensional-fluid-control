module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Tactic

/-!
# The return property of Definition 4.1

An entry in the relation records the two endpoints of one path, its
constant source and the linearized map from an insertion time to the
final time. Analytic admissibility belongs to the choice of the relation.
The minimality argument is independent of the construction of these maps.
-/

@[expose] public section
noncomputable section
namespace Planar.Returns
open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Rule (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V → V → V → (V →L[ℝ] V) → Prop

/-- Only endpoints and the source must belong to the space. -/
def Stable (R : Rule V) (E : Submodule ℝ V) : Prop :=
  ∀ x y f U, R x y f U → x ∈ E → y ∈ E → f ∈ E → ∀ z ∈ E, U z ∈ E

def generated (R : Rule V) (H : Set V) : Submodule ℝ V where
  carrier := {z | ∀ E : Submodule ℝ V, IsClosed (E : Set V) → H ⊆ E → Stable R E → z ∈ E}
  zero_mem' := fun E _ _ _ => E.zero_mem
  add_mem' := fun hx hy E hc hi hs => E.add_mem (hx E hc hi hs) (hy E hc hi hs)
  smul_mem' := fun r _ hx E hc hi hs => E.smul_mem r (hx E hc hi hs)

theorem contains (R : Rule V) (H : Set V) : H ⊆ (generated R H : Set V) :=
  fun _ hx _ _ hi _ => hi hx

theorem minimal {R : Rule V} {H : Set V} {E : Submodule ℝ V}
    (hc : IsClosed (E : Set V)) (hi : H ⊆ E) (hs : Stable R E) : generated R H ≤ E :=
  fun _ hx => hx E hc hi hs

theorem closed (R : Rule V) (H : Set V) : IsClosed (generated R H : Set V) := by
  apply isClosed_of_closure_subset
  intro z hz E hc hi hs
  exact closure_minimal (s := (generated R H : Set V))
    (fun _ h => minimal hc hi hs h) hc hz

theorem stable (R : Rule V) (H : Set V) : Stable R (generated R H) := by
  intro x y f U h hx hy hf z hz E hc hi hs
  have inc := minimal hc hi hs
  exact hs x y f U h (inc hx) (inc hy) (inc hf) z (inc hz)

theorem monotone (R : Rule V) {H G : Set V} (h : H ⊆ G) :
    generated R H ≤ generated R G :=
  minimal (closed R G) (h.trans (contains R G)) (stable R G)

/-- Algebra of the two linearized passages of Proposition 4.3.
The same inhomogeneous response is cancelled by the inverse passage.
The inserted jump is visible through the homogeneous propagator. -/
theorem paired_passage (U : V ≃L[ℝ] V) (offset x z : V) (a : ℝ) :
    U (U.symm (x-offset) + a • z) + offset = x + a • U z := by
  rw [map_add,U.apply_symm_apply,map_smul]
  abel

/-- Difference quotients for a constant path give the interaction
direction once convergence of the linearization is known (the steady interaction rule). -/
theorem interaction {R : Rule V} {E : Submodule ℝ V}
    (hc : IsClosed (E : Set V)) (hs : Stable R E)
    {x f v w : V} (hx : x ∈ E) (hf : f ∈ E) (hv : v ∈ E)
    (U : ℕ → V →L[ℝ] V) (a : ℕ → ℝ)
    (hr : ∀ n, R x x f (U n))
    (hlim : Tendsto (fun n => a n • (v - U n v)) atTop (𝓝 w)) : w ∈ E := by
  apply hc.mem_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    E.smul_mem _ (E.sub_mem hv (hs x x f _ (hr n) hx hx hf v hv))

/-- Polarization for a bilinear convection term on a space of local tests. -/
theorem polarization {D : Type*} [AddCommGroup D] [Module ℝ D]
    (B : D →ₗ[ℝ] D →ₗ[ℝ] V) (E : Submodule ℝ V) :
    (∀ u, B u u ∈ E) ↔ (∀ u v, B u v + B v u ∈ E) := by
  constructor
  · intro h u v
    have hm := E.sub_mem (E.sub_mem (h (u+v)) (h u)) (h v)
    simp only [map_add,LinearMap.add_apply] at hm
    convert hm using 1
    abel
  · intro h u
    have hm := E.smul_mem (1/2 : ℝ) (h u u)
    rw [← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] at hm
    exact hm

end Planar.Returns
