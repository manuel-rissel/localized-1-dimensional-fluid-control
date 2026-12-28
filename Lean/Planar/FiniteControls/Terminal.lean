module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FiniteControls.Family

/-! # From closed Sobolev generation to the full endpoint statement -/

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

open ControlFoundations.ForcedSpace ControlFoundations.PhysicalObservations
open PhysicalPhaseSpace TorusSobolev

/-- A uniform family of last jumps suffices at every positive integral order.
Order zero uses an order-one jump and the inclusion into the energy space. -/
theorem controls_of_jumps (G : ι → C(Torus, Registry.Plane)) (hG : ∀ i, mean (toL2 (G i)) = 0)
    (hj : ∀ {m : ℕ} {ν T : ℝ} {f : ℝ → L2}, 1 ≤ m → 0 < ν → 0 < T →
      (∃ F, ForceCost.Approx m T f F) → ∀ he, LastJump G m ν T f he) :
    Controls G := by
  intro ν T ε hν hT hε r k _ f hf hr x hx v hv L
  have ht : T / 2 ∈ Ioc (0:ℝ) T := ⟨half_pos hT, (half_lt_self hT).le⟩
  by_cases h : 2 ≤ r
  · have h1 : 1 ≤ r := by omega
    have hd : PrescribedForce r T f :=
      ⟨by simpa only [max_eq_right h, max_eq_right h1] using hf,hr⟩
    obtain ⟨u,hu,⟨d⟩⟩ := DelayedBounds.construct hν hT hd hx
    obtain ⟨w,hw,hwe⟩ :=
      d.continuous_phase hν (EnergyApproximation.memLp_data hf) (le_max_left _ _) ht
    exact hits_of_last_jump (le_max_right 2 r) hT hε (energy_data hf) hr hG
      (hj (by omega) hν hT (ForceCost.approximation hd) (ForcedEvolution.free_endpoint hν hd))
      hx hu w hw hwe v hv L
  · have h1 : r ≤ 1 := by omega
    rw [max_eq_left h1] at hf
    have hf₀ : MemL2Hs 0 T f := hf
    obtain ⟨u,hu,⟨d⟩⟩ := Periodic.order_one_data hν hT hx hf₀ hr
    obtain ⟨w,hw,hwe⟩ := Periodic.order_one_continuous_phase d hν hf₀ ht
    exact hits_of_last_jump h1 hT hε hf₀ hr hG
      (hj le_rfl hν hT (Periodic.order_one_approx hf₀ hr)
        (Periodic.OrderOne.free_endpoint hν hf₀ hr))
      hx hu w hw hwe v hv L

/-- A sufficient spatial condition. All quantifiers here refer only to
smooth fields and closed subspaces of the ordinary Sobolev spaces. -/
def Generates (g : ι → SmoothField) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ A : Submodule ℝ (Sobolev (m : ℝ)),
    IsClosed (A : Set (Sobolev (m : ℝ))) → ScalarForcing.MixedClosure A →
    (∀ i, realize m (g i) ∈ A) → strong m ≤ A

theorem mean_representative {g : SmoothField} (hg : PhysicalMean.physicalMean g = 0) :
    mean (toL2 (representativeField g)) = 0 := by
  rw [toL2_representativeField]
  have hm : meanMap (physical g) = 0 := by
    rw [meanMap_apply,physical,PeriodL2.mean_smooth_zero_iff,
      PeriodFourier.physicalMean_rescale,hg,smul_zero]
  have h : mean (physical g) = mean (0 : L2) := (meanMap_eq_iff _ _).mp (hm.trans (map_zero _).symm)
  simpa only [← ForcedMean.meanCLM_apply,map_zero] using h

/-- Interaction and Sobolev density imply approximate controllability
with simultaneous exact prescribed observations. -/
theorem controls_of_generates (g : ι → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, PhysicalMean.physicalMean (g i) = 0)
    (h : Generates g) : Controls (fun i => representativeField (g i)) := by
  let G := fun i => representativeField (g i)
  apply controls_of_jumps G (fun i => mean_representative (hz i))
  intro m ν T f hm hν hT hf he K _ _ _ b V
  have hν' := div_pos hν (sq_pos_of_pos period_pos)
  let D := ConstructedSmoothEvolution.freeData _ hν'
  let Q := ForceCost.Q m f (ForcedStability.forceCost m (ν/period^2))
  let e := evolution K G m ν T f he
  have H : Model e hν' D Q := model he K hm hν hT hf G D
  have hall : strong m ≤ ambient e H.idle :=
    h m hm _ (isClosed_ambient _ _) (ScalarForcing.mixedClosure e hν' hm D Q H)
      (fun i => index_mem he hm hν hf H.idle i (hg i) (hz i) rfl)
  exact jump_relates e H.idle (ContinuousLinearMap.compLeftContinuous ℝ K (direction m) V)
    (fun p => (V p).property.1) (fun p => hall (V p).property) _

end Planar.FiniteControls
