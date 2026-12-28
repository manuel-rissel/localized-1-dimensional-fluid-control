module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FiniteControls.Reach
public import Planar.Periodic.Family

/-! # Mean balance for any number of zero-mean profiles -/

@[expose] public noncomputable section
namespace Planar.FiniteControls
open Set Filter MeasureTheory FlowAnalysis ControlFoundations
open ControlFoundations.Registry
open RealSmoothSobolev (SmoothField realize smooth periodic)
open ControlFoundations.PhysicalObservations (representativeField realization strong)
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedReach (FreeEndpoint)
attribute [local irreducible] TorusSobolev.HasOrder
open scoped Topology InnerProductSpace ContDiff
variable {ι : Type} [Fintype ι]
set_option maxHeartbeats 1500000

variable {T ν : ℝ} {x y : L2} {f : ℝ → L2} {G : ι → C(Torus, Registry.Plane)}

theorem energy_data {r : ℕ} (hf : MemL2Hs r T f) : MemL2Hs 0 T f := by
  have h := EnergyApproximation.memLp_data hf
  refine ⟨h.aestronglyMeasurable, Eventually.of_forall (fun _ => SobolevNorm.memHs_zero _), ?_⟩
  simp only [SobolevNorm.hsNorm_zero, ordinaryL2Norm, mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).const_mul _

theorem energy_total (hf : MemL2Hs 0 T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (G : ι → C(Torus, Registry.Plane)) {c : ι → ℝ → ℝ} (hc : Signals T c) :
    MemL2Hs 0 T (total f G c) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (total f G c t)) := by
  classical
  let F (s : Finset ι) (t : ℝ) := f t + ∑ i ∈ s, c i t • toL2 (G i)
  suffices ∀ s, MemL2Hs 0 T (F s) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (F s t)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [F] using And.intro hf hr
  | @insert i s h ih =>
    have he : F (insert i s) = fun t => F s t + c i t • toL2 (G i) := by
      funext t
      simp only [F,Finset.sum_insert h]
      abel
    rw [he]
    exact Periodic.energy_add_profile ih.1 ih.2 (G i) (hc i).1.continuous

theorem reached_mean (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs 0 T f) (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hG : ∀ i, mean (toL2 (G i)) = 0) (h : Reach G ν f 0 T x y) :
    Velocity y ∧ mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) := by
  obtain ⟨c,hc,v,hv,hend⟩ := h.at_zero
  obtain ⟨hf',hr'⟩ := energy_total hf hr G hc
  have hm : ∀ t, mean (total f G c t) = mean (f t) := by
    intro t
    rw [← ForcedMean.meanCLM_apply,total,map_add,map_sum]
    simp only [map_smul,ForcedMean.meanCLM_apply,hG,smul_zero,Finset.sum_const_zero,add_zero]
  rw [← hend]
  refine ⟨hv.solenoidal T (right_mem_Icc.mpr hT.le), ?_⟩
  rw [Periodic.energy_mean hT hx hf' hr' hv]
  simp only [hm]

end Planar.FiniteControls
