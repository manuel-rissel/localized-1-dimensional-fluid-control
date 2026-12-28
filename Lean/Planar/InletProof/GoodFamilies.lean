module

public import Planar.InletProof.GoodTests
public import Boundary.Uniform

/-! # Approximating entire finite-dimensional velocity families -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Metric
variable {A : Set Plane} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- One sequence of affine families suffices for the prescribed observation ball.
There is no uniformity requirement on derivatives of the approximating members. -/
theorem affine_approx {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Submodule ℝ X)
    (i : X →L[ℝ] Y) (h : ∀ x, i x ∈ closure (i '' (D : Set X)))
    (s : X) (R : E →L[ℝ] X) (r η : ℝ) (hη : 0 < η) :
    ∃ t : X, ∃ Q : E →L[ℝ] X, (∀ p, t + Q p ∈ D) ∧
      ∀ p ∈ closedBall (0:E) r, ‖i (t + Q p) - i (s + R p)‖ < η := by
  have H (x : X) : ∃ v : ℕ → X, (∀ n, v n ∈ D) ∧
      Tendsto (fun n => i (v n)) atTop (𝓝 (i x)) := by
    obtain ⟨u,hu,hv⟩ := mem_closure_iff_seq_limit.mp (h x)
    choose v hd he using hu
    exact ⟨v,hd,hv.congr (fun n => (he n).symm)⟩
  obtain ⟨t,ht,h₀⟩ := H s
  let b := Module.finBasis ℝ E
  choose v hv hv' using fun k => H (R (b k))
  let Q (n : ℕ) := (b.constr ℝ (fun k => v k n)).toContinuousLinearMap
  have hQ (n : ℕ) (k : Fin (Module.finrank ℝ E)) : Q n (b k) = v k n := by
    change b.constr ℝ (fun k => v k n) (b k) = _
    rw [Module.Basis.constr_basis]
  have eq (p : E) (n : ℕ) : Q n p = ∑ k, b.repr p k • v k n := by
    conv => lhs; rw [← b.sum_repr p]
    simp only [map_sum,map_smul,hQ]
  let f (a : X) (A : E →L[ℝ] X) : E →ᵃ[ℝ] Y :=
    AffineMap.mk' (fun p => i (a + A p)) (i.comp A).toLinearMap 0 (by
      intro p
      simp [vsub_eq_sub,vadd_eq_add,add_comm])
  have hh : ∀ᶠ n in atTop, ∀ p ∈ closedBall (0:E) r,
      ‖f (t n) (Q n) p - f s R p‖ < η := by
    apply Boundary.uniform_affine (fun n => f (t n) (Q n)) (f s R) _ r η hη
    intro p
    change Tendsto (fun n => i (t n + Q n p)) atTop (𝓝 (i (s + R p)))
    simp only [map_add]
    apply h₀.add
    have hr := congrArg (i.comp R) (b.sum_repr p)
    simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply] at hr
    rw [← hr]
    simp only [eq,map_sum,map_smul]
    exact tendsto_finsetSum _ (fun k _ => (hv' k).const_smul _)
  obtain ⟨n,hn⟩ := hh.exists
  refine ⟨t n,Q n,fun p => D.add_mem (ht n) ?_,hn⟩
  rw [eq]
  exact D.sum_mem fun k _ => D.smul_mem _ (hv k n)

theorem good_family (dom : Domain Ω Γ) (ha : IsOpen A) (hs : A ⊆ Ω)
    (ht : Transverse Ω A) (s : TestSpace Ω) (R : E →L[ℝ] TestSpace Ω)
    (r η : ℝ) (hη : 0 < η) :
    ∃ t : TestSpace Ω, ∃ Q : E →L[ℝ] TestSpace Ω,
      (∀ p, tsupport (representative Ω (t + Q p)) ⊆ A) ∧
      ∀ p ∈ closedBall (0:E) r, ‖velocity dom (t + Q p) - velocity dom (s + R p)‖ < η :=
  affine_approx (goodTests Ω A) _ (good_dense dom ha hs ht) s R r η hη

end Planar.InletProof
