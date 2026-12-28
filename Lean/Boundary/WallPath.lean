module
public import Boundary.DriftSolve

/-!
# Homogeneous transport and diffusion with a prescribed scalar trace

The boundary value is represented by an arbitrary smooth extension at
each admissible time. Subtracting this extension puts the pair of the
scalar and its gradient in the Dirichlet graph.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace ContDiff
variable {Ω : Set Plane}

def LiftGraph (z : Scalar Ω) (W : H Ω) (f : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ (r : Scalar Ω) (G : H Ω), DirichletGraph r G ∧
    (∀ᵐ x ∂volume.restrict Ω, z x = r x + f x) ∧
    (∀ᵐ x ∂volume.restrict Ω, W x = G x + gradient f x)

structure WallPath (κ S : ℝ) (D : ℝ → Scalar Ω →L[ℝ] H Ω) (z : ℝ → Scalar Ω)
    (W : ℝ → H Ω) (f : ℝ → Plane → ℝ) : Prop where
  continuous : ContinuousOn z (Icc 0 S)
  gradient : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), LiftGraph (z t) (W t) (f t)
  dissipation : MemLp W 2 (volume.restrict (Icc 0 S))
  drift : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), DriftMultiplier (D t)
  bound : MemLp D 2 (volume.restrict (Icc 0 S))
  equation : WeakFlux S z (fun t => D t (z t) - κ • W t)

theorem drift_memLp {D : ℝ → Scalar Ω →L[ℝ] H Ω} {S : ℝ} {z : ℝ → Scalar Ω}
    (hm : MemLp D 2 (volume.restrict (Icc 0 S))) (hz : ContinuousOn z (Icc 0 S)) :
    MemLp (fun t => D t (z t)) 2 (volume.restrict (Icc 0 S)) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have he : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine hm.of_le_mul (c := M) (he.comp_aestronglyMeasurable
    (hm.aestronglyMeasurable.prodMk (hz.aestronglyMeasurable measurableSet_Icc))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((D t).le_opNorm (z t)).trans
    ((mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem WallPath.flux {κ S : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω} {z : ℝ → Scalar Ω}
    {W : ℝ → H Ω} {f : ℝ → Plane → ℝ} (p : WallPath κ S D z W f) :
    MemLp (fun t => D t (z t) - κ • W t) 2 (volume.restrict (Icc 0 S)) :=
  (drift_memLp p.bound p.continuous).sub (p.dissipation.const_smul κ)

end LocalizedBoundary
