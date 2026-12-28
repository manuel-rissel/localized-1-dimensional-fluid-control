module

public import PDE.Spaces.Sobolev.Variational.Spaces.ZeroBoundaryCoordinates

/-!
# From the PDEAtlas Sobolev graph to a weak derivative of the gradient

For the derivative in direction i of component j, take the row labelled
[j,i] of the second-order graph. Cancelling the first derivative [j]
uses only agreement of the base coordinates. Vector testing is obtained
by projecting the test to each coordinate and summing finite integrals.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open MeasureTheory TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev InnerProductSpace Distributions

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- The weak derivatives of the scalar gradient components assemble
into the ordinary vector-valued weak-derivative identity. -/
theorem atlas_vector_test (i : Fin n)
    (u v : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict Ω))
    (hw : ∀ j : Fin n, HasWeakDerivativeOn Ω [i] (fun x => u x j) (fun x => v x j))
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hk : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    (∫ x in Ω, ⟪q x,v x⟫_ℝ) =
      -(∫ x in Ω, ⟪fderiv ℝ q x (EuclideanSpace.single i 1),u x⟫_ℝ) := by
  let p (j : Fin n) := (EuclideanSpace.proj (𝕜 := ℝ) j)
  let φ (j : Fin n) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    _root_.TestFunction.mk (p j ∘ q) ((p j).contDiff.comp hq)
      (hk.comp_left (map_zero (p j))) (Set.subset_univ _)
  have hφ (j : Fin n) : tsupport (φ j).toFun ⊆ Ω :=
    (tsupport_comp_subset (map_zero (p j)) q).trans hs
  let a (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) := v x j * (φ j).toFun x
  let b (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :=
    u x j * PDE.iteratedPartialDeriv [i] (φ j).toFun x
  have ha (j : Fin n) : IntegrableOn (a j) Ω :=
    (hw j).integrable_mul_testFunction (φ j) (hφ j)
  have hb (j : Fin n) : IntegrableOn (b j) Ω :=
    (hw j).integrable_mul_iteratedPartialDeriv (φ j) (hφ j)
  have he (j : Fin n) : (∫ x in Ω, b j x) = -(∫ x in Ω, a j x) := by
    have h := (hw j).integral_identity (φ j) (hφ j)
    simp only [List.length_cons,List.length_nil,zero_add,pow_one,neg_one_mul] at h
    exact h
  have hd (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
      PDE.iteratedPartialDeriv [i] (φ j).toFun x =
        fderiv ℝ q x (EuclideanSpace.single i 1) j := by
    change fderiv ℝ (p j ∘ q) x (EuclideanSpace.single i 1) = _
    rw [((p j).hasFDerivAt.comp x (hq.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  have hl (x : EuclideanSpace ℝ (Fin n)) : ⟪q x,v x⟫_ℝ = ∑ j, a j x := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => (Real.inner_apply _ _).trans (mul_comm _ _)
  have hr (x : EuclideanSpace ℝ (Fin n)) :
      ⟪fderiv ℝ q x (EuclideanSpace.single i 1),u x⟫_ℝ = ∑ j, b j x := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [b]
    rw [hd,Real.inner_apply,mul_comm]
  simp only [hl,hr]
  rw [integral_finsetSum _ (fun j _ => ha j),integral_finsetSum _ (fun j _ => hb j)]
  simp only [he,Finset.sum_neg_distrib,neg_neg]

/-- The Euclidean weak derivative rows of the H¹₀ gradient are supplied
by any H² representative of the same scalar field. -/
theorem atlas_jet (_ho : IsOpen Ω) (U : W^{2,2}(Ω)) (u : H¹₀(Ω))
    (h : wkpBaseCoordinateCLM U = baseCoordCLM u) :
    ∃ D : Fin n → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict Ω),
      ∀ (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q → tsupport q ⊆ Ω → ∀ i,
          (∫ x in Ω, ⟪q x,D i x⟫_ℝ) =
            -(∫ x in Ω, ⟪fderiv ℝ q x (EuclideanSpace.single i 1),(∇ (u : H¹(Ω))) x⟫_ℝ) := by
  let g (i j : Fin n) : DerivLp n 2 Ω :=
    (U : WkpAmbientOn n 2 2 Ω) (derivIndexOfList [j,i] (by simp))
  let D := fun i => Lp.euclideanTuple (g i)
  refine ⟨D, ?_⟩
  intro q hq hk hs i
  refine atlas_vector_test i _ _ ?_ q hq hk hs
  intro j
  have h₁ : HasWeakDerivativeOn Ω [j] (baseCoordCLM u) (derivCoordCLM j u) := by
    simpa only [firstDerivIndex_one,baseCoordCLM_apply,derivCoordCLM_apply] using
      (u : H¹(Ω)).property.hasWeakDerivativeOn_first (by norm_num) j
  have h₂ : HasWeakDerivativeOn Ω [j,i] (baseCoordCLM u) (g i j) := by
    rw [← h]
    exact U.property.hasWeakDerivativeOn_list [j,i] (by simp)
  apply (h₁.cancel_prefix_append_single i h₂).congr_ae
  · filter_upwards [gradientCLM_apply_ae u] with x hx
    exact (hx j).symm
  · filter_upwards [Lp.euclideanTuple_apply_ae (g i)] with x hx
    exact (hx j).symm

end LocalizedBoundary
