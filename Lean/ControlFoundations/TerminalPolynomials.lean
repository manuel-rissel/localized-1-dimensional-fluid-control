module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SobolevObservations
public import FlowAnalysis.RealSobolevDensity

/-!
# Trigonometric polynomials for the observation correction

Use symmetric Fourier cutoffs to approximate each smooth solenoidal
mean-free increment. Composing with the dense Sobolev inclusion allows
the correction and the full parameter family to take values in the
space of trigonometric polynomials.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.TerminalPolynomials

open Set FlowAnalysis RealSmoothSobolev PhysicalPhaseSpace PhysicalControlMomentum
open RealSobolevDensity SobolevObservations
open PhysicalObservations (strong)

attribute [local irreducible] TorusSobolev.HasOrder

/-- Real, solenoidal, mean-free increments with finite Fourier support. -/
def space (m : ℕ) : Submodule ℝ (strong m) where
  carrier := {d | ∃ S : Finset FourierLeray.Frequency,
    ∀ k ∉ S, TorusFourier.fourier d.val.val k = 0}
  zero_mem' := by
    refine ⟨∅,fun k _ => ?_⟩
    change TorusFourier.fourier 0 k = 0
    rw [map_zero]
    rfl
  add_mem' := by
    classical
    rintro u v ⟨S,hS⟩ ⟨T,hT⟩
    refine ⟨S ∪ T,?_⟩
    intro k hk
    have hs : k ∉ S := fun h => hk (Finset.mem_union_left _ h)
    have ht : k ∉ T := fun h => hk (Finset.mem_union_right _ h)
    change TorusFourier.fourier (u.val.val + v.val.val) k = 0
    rw [map_add,lp.coeFn_add,Pi.add_apply,hS k hs,hT k ht,add_zero]
  smul_mem' := by
    rintro c v ⟨S,hS⟩
    refine ⟨S,?_⟩
    intro k hk
    have h : TorusFourier.fourier (c • v.val.val) = c • TorusFourier.fourier v.val.val :=
      (TorusFourier.fourier.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul c v.val.val
    change TorusFourier.fourier (c • v.val.val) k = 0
    rw [h,lp.coeFn_smul,Pi.smul_apply,hS k hk,smul_zero]

/-- Symmetric cutoffs preserve the real, divergence and mean constraints. -/
theorem dense (m : ℕ) : DenseRange (space m).subtypeL := by
  intro d
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hr : TorusReal.IsReal d.val.val := by
    obtain ⟨v,_,he⟩ := (mem_smoothStates_iff m _).mp d.property.1
    rw [← he]
    exact RealSobolevReality.realize_isReal m v
  have hp : TorusFourier.leray d.val.val = d.val.val :=
    congrArg Subtype.val (projection_eq_self_of_mem_smoothStates m d.property.1)
  obtain ⟨S,hS⟩ := ((Metric.tendsto_nhds.mp
    (smoothApproximation_tendsto m d.val hr)) ε hε).exists
  let y := realize m (smoothApproximation S d.val.val)
  have hy : y ∈ strong m := by
    refine ⟨realize_mem_smoothStates m _ (smoothApproximation_divergence S _ hr hp),?_⟩
    change momentum m y = 0
    exact (mean_smoothApproximation m S _ hr).trans d.property.2
  have hfin : (⟨y,hy⟩ : strong m) ∈ space m := by
    refine ⟨symmetricSet S,?_⟩
    intro k hk
    change TorusFourier.fourier (realize m (smoothApproximation S d.val.val)).val k = 0
    rw [realize_smoothApproximation m S _ hr]
    exact (truncateL2_fourier (symmetricSet S) d.val.val k).trans (ite_eq_right hk)
  exact ⟨⟨y,hy⟩,⟨⟨_,hfin⟩,rfl⟩,(dist_comm _ _).trans_lt hS⟩

variable {r m : ℕ}

/-- Evaluate a polynomial increment on the physical torus at order r. -/
def embed (hle : r ≤ m) : space m →L[ℝ] variations r :=
  (inclusion hle).comp (space m).subtypeL

theorem dense_embed (hle : r ≤ m) : DenseRange (embed hle) :=
  (inclusion_dense hle).comp (dense m) (inclusion hle).continuous

private def coefficient (m : ℕ) (k : FourierLeray.Frequency) :
    space m →ₗ[ℝ] FourierLeray.Coefficient where
  toFun v := TorusFourier.fourier v.val.val.val k
  map_add' u v := by
    change TorusFourier.fourier (u.val.val.val + v.val.val.val) k = _
    rw [map_add,lp.coeFn_add,Pi.add_apply]
  map_smul' c v := by
    have h : TorusFourier.fourier (c • v.val.val.val) = c • TorusFourier.fourier v.val.val.val :=
      (TorusFourier.fourier.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul c v.val.val.val
    change TorusFourier.fourier (c • v.val.val.val) k = _
    rw [h,lp.coeFn_smul,Pi.smul_apply]
    rfl

/-- The corrected polynomial and the full affine family in the Brouwer
argument use one fixed finite set of frequencies. -/
theorem common_support {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : space m) (R : E →L[ℝ] space m) :
    ∃ S : Finset FourierLeray.Frequency, ∀ p : E,
      ∀ k ∉ S, TorusFourier.fourier (s + R p).val.val.val k = 0 := by
  classical
  let b := Module.finBasis ℝ E
  obtain ⟨T,hT⟩ := s.property
  have hfin (i : Fin (Module.finrank ℝ E)) :
      ∃ U : Finset FourierLeray.Frequency, ∀ k ∉ U, coefficient m k (R (b i)) = 0 :=
    (R (b i)).property
  choose U hU using hfin
  refine ⟨T ∪ Finset.univ.biUnion U,?_⟩
  intro p k hk
  have hs : coefficient m k s = 0 := hT k (fun h => hk (Finset.mem_union_left _ h))
  have hR (i) : coefficient m k (R (b i)) = 0 :=
    hU i k (fun h => hk (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ i,h⟩)))
  change coefficient m k (s + R p) = 0
  rw [map_add,hs,zero_add,← b.sum_repr p,map_sum,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,map_smul,hR,smul_zero]

end ControlFoundations.TerminalPolynomials
