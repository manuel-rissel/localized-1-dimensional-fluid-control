module

public import SingleControl.PulseApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reconstructed packet estimates for continuous data

The bounds now concern the inverse of the actual Sobolev curl operator.
No classical stream function is assumed for the packet. In particular
the mixed jump estimate applies against every L² vorticity of the old fluid.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ ρ C K : ℝ} {A E Ω Γ : Set Plane} {f : Frame L} {p : Plane → ℝ}

structure PhysicalBounds (dom : Domain Ω Γ) (ρ C : ℝ) (z : Scalar Ω) : Prop where
  pos : 0 < ρ
  nn : 0 ≤ C
  kinetic : ‖recover dom z‖ ^ 2 ≤ C*ρ
  potential : ‖potentialMap dom z‖ ≤ C*ρ*√(volume.real Ω)
  uniform : ∀ᵐ x ∂volume.restrict Ω, |potentialMap dom z x| ≤ C*ρ
  speed : ∀ᵐ x ∂volume.restrict Ω, ‖recover dom z x‖ ≤ C

namespace PhysicalBounds
variable {dom : Domain Ω Γ} {z : Scalar Ω}

theorem mono (h : PhysicalBounds dom ρ C z) (hc : C ≤ K) : PhysicalBounds dom ρ K z := by
  have he := mul_le_mul_of_nonneg_right hc h.pos.le
  exact ⟨h.pos,h.nn.trans hc,h.kinetic.trans he,
    h.potential.trans (mul_le_mul_of_nonneg_right he (sqrt_nonneg _)),
    h.uniform.mono (fun _ hx => hx.trans he),h.speed.mono (fun _ hx => hx.trans hc)⟩

theorem limit {v : ℕ → Scalar Ω} (ht : Tendsto v atTop (𝓝 z))
    (h : ∀ n, PhysicalBounds dom ρ C (v n)) : PhysicalBounds dom ρ C z := by
  have hu := ((recover dom).continuous.tendsto _).comp ht
  have hw := ((potentialMap dom).continuous.tendsto _).comp ht
  refine ⟨(h 0).pos,(h 0).nn,le_of_tendsto' (hu.norm.pow 2) (fun n => (h n).kinetic),
    le_of_tendsto' hw.norm (fun n => (h n).potential),?_,?_⟩
  · obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
    filter_upwards [hn,ae_all_iff.mpr (fun i => (h (n i)).uniform)] with x hx hx'
    exact le_of_tendsto' hx.abs hx'
  · obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
    filter_upwards [hn,ae_all_iff.mpr (fun i => (h (n i)).speed)] with x hx hx'
    exact le_of_tendsto' hx.norm hx'

theorem dual (h : PhysicalBounds dom ρ C z) (w : Scalar Ω) :
    |⟪recover dom z,recover dom w⟫_ℝ| ≤ C*ρ*√(volume.real Ω)*‖w‖ := by
  rw [← abs_neg,← potential_pairing,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h.potential (norm_nonneg _))

theorem jump (h : PhysicalBounds dom ρ C z) (w : Scalar Ω) :
    |‖recover dom (z+w)‖^2-‖recover dom w‖^2| ≤
      C*ρ*(2*√(volume.real Ω)*‖w‖+1) := by
  rw [map_add,norm_add_sq_real]
  have he := h.dual w
  rw [abs_le] at he ⊢
  constructor <;> linarith [h.kinetic,sq_nonneg ‖recover dom z‖]

end PhysicalBounds

namespace Tube
variable (T : Tube f A E δ)
include T

theorem physical_bounds (dom : Domain (interior A) Γ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p : Plane → ℝ,
      ∀ hp : Envelope f A E δ ρ K p, PhysicalBounds dom ρ C (scalar T.compact hp.cont) := by
  obtain ⟨M,hM,hm⟩ := T.energy_bound (K+1) (by positivity)
  obtain ⟨B,hB,hb⟩ := T.velocity_estimate (K+1) (by positivity)
  let C := max M (‖vectorEquiv.toContinuousLinearMap‖*B)
  have hc : M ≤ C := le_max_left _ _
  have hC := hM.trans hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hm,hb] with ρ he hv
  intro p hp
  obtain ⟨z,ht,hz⟩ := hp.smooth_sequence T
  apply PhysicalBounds.limit ht
  intro n
  obtain ⟨q,hq,hq',hn⟩ := hz n
  obtain ⟨ψ,hs,hu⟩ := T.stream_exists dom hq hn
  have hw := T.potential_identify dom hs hu
  have h := (he q ψ hq' hs).mono hp.pos hc
  refine ⟨hp.pos,hC,?_,?_,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq,value_pairing hu hu]
    exact h.velocity
  · rw [hw,scalar_norm]
    exact h.potential
  · rw [hw]
    filter_upwards [scalar_ae T.compact hs.regular.continuous.continuousOn,
      ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
    rw [hx]
    exact h.uniform x (interior_subset hi)
  · filter_upwards [hu,ae_restrict_mem dom.isOpen.measurableSet] with x hx hi
    rw [hx,Function.comp_apply]
    exact (velocity_norm _ _).trans ((mul_le_mul_of_nonneg_left (hv q ψ hq' hs x hi)
      (norm_nonneg _)).trans (le_max_right _ _))

end Tube
end SingleControl.Pulse.Cartesian
