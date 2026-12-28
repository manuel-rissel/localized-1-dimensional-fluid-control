module
public import SingleControl.Theorems.JointPacketCommon

/-! # Finite superposition for the actual weak passive equation -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter MeasureTheory Topology LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped InnerProductSpace

variable {Ω : Set Plane} {ι : Type} [Fintype ι] {s : Slot}

theorem passive_flux_sum {P : ι → ℝ → Scalar Ω} {A : ι → ℝ → H Ω}
    (ha : ∀ i, PassiveFlux s (P i) (A i)) :
    PassiveFlux s (fun t => ∑ i, P i t) (fun t => ∑ i, A i t) := by
  refine ⟨Finset.sum_eq_zero (fun i _ => (ha i).initial),?_,
    memLp_finsetSum _ (fun i _ => (ha i).square)⟩
  intro q t ht
  have := Flux.finite_duration s.stop s.r
  have hi (i : ι) : IntegrableOn (A i) (Ioc (s.stop-s.r^2) t) :=
    IntegrableOn.mono_set ((ha i).square.integrable (by norm_num))
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  rw [← Finset.sum_sub_distrib,inner_sum,intervalIntegral.integral_of_le ht.1,
    integral_finsetSum _ (fun i _ => hi i),inner_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← intervalIntegral.integral_of_le ht.1]
    exact (ha i).motion _ t ht

theorem bounded_term_sum (P : ι → Scalar Ω) {V : H Ω} {C : ℝ}
    (hc : 0 ≤ C) (hv : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C) :
    Flux.term (∑ i, P i) V = ∑ i, Flux.term (P i) V := by
  have he : ∀ᵐ x ∂volume.restrict Ω, ∀ i, Flux.term (P i) V x = P i x • V x :=
    ae_all_iff.mpr fun i => (Flux.bounded (P i) hc hv).1.ae
  apply Lp.ext
  filter_upwards [he,(Flux.bounded (∑ i, P i) hc hv).1.ae,
    Lp.coeFn_finsetSum Finset.univ P,Lp.coeFn_finsetSum Finset.univ (fun i => Flux.term (P i) V)]
    with x h h₁ h₂ h₃
  rw [h₁,h₂,h₃,Finset.sum_apply,Finset.sum_apply,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => (h i).symm

theorem passive_signed_sum {P : ι → ℝ → Scalar Ω} {G : ι → ℝ → H Ω}
    {V : H Ω} {C : ℝ} {σ : ℝ → ℝ}
    (hc : 0 ≤ C) (hv : ∀ᵐ x ∂volume.restrict Ω, ‖V x‖ ≤ C)
    (ha : ∀ i, PassiveFlux s (P i) (Calibration.signedDrift σ V (P i) - G i)) :
    PassiveFlux s (fun t => ∑ i, P i t)
      (Calibration.signedDrift σ V (fun t => ∑ i, P i t) - fun t => ∑ i, G i t) := by
  have hf := passive_flux_sum ha
  have he : (fun t => ∑ i, (Calibration.signedDrift σ V (P i) - G i) t) =
      Calibration.signedDrift σ V (fun t => ∑ i, P i t) - fun t => ∑ i, G i t := by
    funext t
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,Calibration.signedDrift,
      bounded_term_sum _ hc hv,Finset.smul_sum]
  rw [he] at hf
  exact hf

theorem dirichlet_graph_sum {z : ι → Scalar Ω} {g : ι → H Ω}
    (ha : ∀ i, DirichletGraph (z i) (g i)) :
    DirichletGraph (∑ i, z i) (∑ i, g i) := by
  choose q hq hg using ha
  refine ⟨fun n => ∑ i, q i n,?_,?_⟩
  · simp only [Submodule.coe_sum]
    exact tendsto_finsetSum _ (fun i _ => hq i)
  simp only [map_sum]
  exact tendsto_finsetSum _ (fun i _ => hg i)

end SingleControl.SignedRealization
