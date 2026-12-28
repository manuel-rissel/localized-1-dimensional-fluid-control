module
public import Boundary.ModeSystem

/-!
# Coordinates for a finite family of velocity modes

Send each Euclidean coordinate vector to its velocity jet. Taking the
physical value of this map gives an isometry by orthonormality of the
Dirichlet velocity modes. The same coordinates work for both maps.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial
open scoped InnerProductSpace

variable {Ω Γ : Set Plane}

theorem Domain.mode_basis (h : Domain Ω Γ) (m : DirichletModes Ω) (s : Finset m.ι) :
    ∃ (j : EuclideanSpace ℝ (↥s) →ₗᵢ[ℝ] H Ω) (jet : EuclideanSpace ℝ (↥s) →L[ℝ] X Ω),
      (∀ u, val Ω (jet u) = j u) ∧ (∀ i ∈ s, ∃ w, jet w = h.modeJet m i) ∧
      (∀ i ∉ s, ∀ u, ⟪(m.velocity i).val,j u⟫_ℝ = 0) := by
  let b := EuclideanSpace.basisFun (↥s) ℝ
  let v : (↥s) → X Ω := fun i => h.modeJet m i.val
  let jet := (b.toBasis.constr ℝ v).toContinuousLinearMap
  let T := ((val Ω).comp jet).toLinearMap
  have hj (i : ↥s) : jet (b i) = h.modeJet m i.val := by
    change b.toBasis.constr ℝ v (b i) = v i
    simpa only [OrthonormalBasis.coe_toBasis] using b.toBasis.constr_basis ℝ v i
  have hT (i : ↥s) : T (b i) = (m.velocity i.val).val := by
    change val Ω (jet (b i)) = _
    rw [hj,h.modeJet_val]
  have hb : Orthonormal ℝ ⇑b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]
    exact b.orthonormal
  have ho : Orthonormal ℝ (T ∘ b.toBasis) := by
    rw [OrthonormalBasis.coe_toBasis]
    have he : T ∘ b = (Solenoidal Ω).subtypeₗᵢ ∘ (m.velocity ∘ (Subtype.val : (↥s) → m.ι)) :=
      funext hT
    rw [he]
    exact (m.velocity_orthonormal.comp _ Subtype.val_injective).comp_linearIsometry _
  refine ⟨T.isometryOfOrthonormal hb ho,jet,fun _ => rfl,fun i hi => ⟨b ⟨i,hi⟩,hj _⟩,?_⟩
  intro i hi u
  change ⟪(m.velocity i).val,T u⟫_ℝ = 0
  rw [← b.sum_repr u,map_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro k _
  have hne : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
  rw [map_smul,hT,real_inner_smul_right]
  exact mul_eq_zero_of_right _ (m.velocity_orthonormal.inner_eq_zero hne)

end LocalizedBoundary
