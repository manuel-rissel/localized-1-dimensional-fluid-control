module

public import Boundary.BalanceEquation
public import Boundary.SpectralDirichlet

/-!
# Enstrophy in a finite Dirichlet space

Only the finitely many integrated equations against scalar eigenfunctions
are needed here. To test with the state at a fixed time, multiply each
identity by its coefficient at that time and sum. The chain rule for
increments then applies without differentiability of the forcing.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Spatial Set Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {Ω : Set Plane}

namespace Galerkin

variable (m : DirichletModes Ω) (s : Finset m.ι) (c : m.ι → ℝ → ℝ)

def scalar (t : ℝ) : Scalar Ω := ∑ i ∈ s, c i t • m.e i

def grad (t : ℝ) : H Ω := ∑ i ∈ s, c i t • m.G i

theorem graph (t : ℝ) : DirichletGraph (scalar m s c t) (grad m s c t) := by
  classical
  unfold scalar grad
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, tendsto_const_nhds, by simpa only [map_zero] using
      (tendsto_const_nhds (x := (0 : H Ω)) (f := atTop) : Tendsto _ (atTop : Filter ℕ) _)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨p,hp,hg⟩ := ((m.weak i).smul (c i t)).graph
    obtain ⟨q,hq,hk⟩ := ih
    exact ⟨fun n => p n + q n, hp.add hq, (hg.add hk).congr (fun n => (map_add _ _ _).symm)⟩

variable {S ν b δ : ℝ} {F A : ℝ → H Ω}

/-- The Galerkin equations before energy testing. -/
def Equations (S : ℝ) (A : ℝ → H Ω) : Prop :=
  ∀ i ∈ s, ∀ u ∈ Icc 0 S, ⟪m.e i,scalar m s c u - scalar m s c 0⟫_ℝ =
    ⟪m.G i, ∫ r in (0:ℝ)..u, A r⟫_ℝ

theorem energy (hc : ∀ i ∈ s, ContinuousOn (c i) (Icc 0 S))
    (ha : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hl : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      FluxLaw ν δ (F (fastTime b S δ t)) (scalar m s c t) (grad m s c t) (A t))
    (he : Equations m s c S A) :
    ScalarEnergy ν b S δ F (scalar m s c) (grad m s c) := by
  have hz : ContinuousOn (scalar m s c) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i hi => (hc i hi).smul continuousOn_const
  have hg : ContinuousOn (grad m s c) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i hi => (hc i hi).smul continuousOn_const
  have hG : MemLp (grad m s c) 2 (volume.restrict (Icc 0 S)) := by
    rw [memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable measurableSet_Icc)]
    exact (hg.norm.pow 2).integrableOn_compact isCompact_Icc
  refine scalarEnergy_of_increments hz hG
    (Eventually.of_forall (graph m s c)) ha hl ?_
  filter_upwards with t
  intro u hu
  change ⟪∑ i ∈ s, c i t • m.e i, _⟫_ℝ = ⟪∑ i ∈ s, c i t • m.G i, _⟫_ℝ
  rw [sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left,real_inner_smul_left,he i hi u hu]

/-- The advective, diffusive and forcing terms in the finite ODE. -/
def flux (ν b S δ : ℝ) (F : ℝ → H Ω) (D : ℝ → Scalar Ω →L[ℝ] H Ω) (t : ℝ) :=
  D t (scalar m s c t) - (δ*ν) • grad m s c t + δ • turnField Ω (F (fastTime b S δ t))

/-- A prescribed drift acting by bounded multiplication gives cancellation.
The bound may depend on the dimension. It does not enter the balance. -/
theorem forced (hc : ∀ i ∈ s, ContinuousOn (c i) (Icc 0 S))
    {D : ℝ → Scalar Ω →L[ℝ] H Ω}
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 S), DriftMultiplier (D t))
    (hD : MemLp D 2 (volume.restrict (Icc 0 S)))
    (hf : MemLp (fun t => F (fastTime b S δ t)) 2 (volume.restrict (Icc 0 S)))
    (he : Equations m s c S (flux m s c ν b S δ F D)) :
    ScalarEnergy ν b S δ F (scalar m s c) (grad m s c) := by
  have hz : ContinuousOn (scalar m s c) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i hi => (hc i hi).smul continuousOn_const
  have hg : ContinuousOn (grad m s c) (Icc 0 S) :=
    continuousOn_finsetSum _ fun i hi => (hc i hi).smul continuousOn_const
  have hG : MemLp (grad m s c) 2 (volume.restrict (Icc 0 S)) := by
    rw [memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable measurableSet_Icc)]
    exact (hg.norm.pow 2).integrableOn_compact isCompact_Icc
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have ht : MemLp (fun t => D t (scalar m s c t)) 2 (volume.restrict (Icc 0 S)) := by
    have hh : Continuous (fun p : (Scalar Ω →L[ℝ] H Ω) × Scalar Ω => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    refine hD.of_le_mul (c := M) (hh.comp_aestronglyMeasurable
      (hD.aestronglyMeasurable.prodMk (hz.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((D t).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hF := hf.continuousLinearMap_comp (turnField Ω)
  refine energy m s c hc ((ht.sub (hG.const_smul (δ*ν))).add (hF.const_smul δ)) ?_ he
  filter_upwards [hd] with t ht'
  refine ⟨D t,ht',fun q => ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [pairing_turnField]
  ring

end Galerkin
end LocalizedBoundary
