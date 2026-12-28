module

public import SingleControl.PulseLocalPath
public import SingleControl.PulseFixedFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All fixed-grid estimates from a time-local lifted equation
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 550000

variable {Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T M K h γ β C A₀ D : ℝ}

variable {A : Set Plane} {Δ : ℝ}


open SlotEnergy

namespace LocalPath
variable {dom : Domain (interior A) Γ} {Z : ℝ → (Scalar (interior A))} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {u : V (interior A) T} (q : LocalPath dom T γ h A₀ C M p Z l G u)

def sampleFactor (γ A₀ : ℝ) := γ⁻¹*(36*(1+A₀)^2+8)

def Fits (γ A₀ D H h : ℝ) :=
  H*h ≤ 1 ∧ D^2*√(H*h) ≤ 1/32 ∧ A₀*(γ*h+(H*h)^2) ≤ 1/16

theorem fits_small (γ A₀ D H : ℝ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Fits γ A₀ D H h := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun h => H*h) (𝓝[>] 0) (𝓝 0) := by simpa using ht.const_mul H
  have hb : Tendsto (fun h => D^2*√(H*h)) (𝓝[>] 0) (𝓝 0) := by simpa using ha.sqrt.const_mul (D^2)
  have hc : Tendsto (fun h => A₀*(γ*h+(H*h)^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.const_mul γ).add (ha.pow 2)).const_mul A₀
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)),
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with h h₁ h₂ h₃
  exact ⟨h₁.le,h₂.le,h₃.le⟩

def ResidualCost (dom : Domain (interior A) Γ) (C M D : ℝ) :=
  ∀ (ρ e : ℝ), 0 < ρ → ρ ≤ 1 →
    ∀ (P : ℝ → (Scalar (interior A))) (u : Flow), TimePacket dom ρ C e P u →
    ∀ Y : ℝ → (H (interior A)), AEStronglyMeasurable Y (volume.restrict (Flux.times e ρ)) →
    (∀ᵐ t ∂(volume.restrict (Flux.times e ρ)), ∀ᵐ x ∂volume.restrict (interior A), ‖Y t x‖ ≤ M) →
    ∀ S : ℝ, 0 ≤ S → ∀ z : ℝ → (Scalar (interior A)), AEStronglyMeasurable z (volume.restrict (Flux.times e ρ)) →
    (∀ᵐ t ∂(volume.restrict (Flux.times e ρ)), ‖z t‖ ≤ S) → Flux.Bounds dom P z Y ρ e S D

include q

theorem fixed {H : ℝ} (hγ : γ ≤ 1) (hc : 0 ≤ C) (ha : 0 ≤ A₀)
    (hD : ResidualCost dom C M D) (hH : 0 ≤ H) (hb : M ≤ H) (hd : D ≤ H) (hC : C ≤ H)
    (hs : Fits γ A₀ D H h) (pk : Packed T Δ p)
    (sch : History.Started Finset.univ (begins p) (ends p) γ h T)
    (hr : ∀ i, (p i).r ≤ H*h) (hm : ∀ i, (p i).bound ≤ H*h) :
    ∃ a : FixedMesh dom T Δ γ h (sampleFactor γ A₀) H p Z l G u,
      a.W = q.W ∧ a.moved = a.old ∧ a.incoming = (fun i => q.P i (ends p i)) := by
  have hg := mul_pos sch.gap sch.step
  obtain ⟨S,hS⟩ := q.sample hg
  have hv (i : ι) : Flux.Bounds dom (q.P i) Z q.Y (p i).r (p i).stop (S i) D := by
    have hsub := slot_in_time pk i
    exact hD _ _ (p i).pos ((hr i).trans hs.1) _ _ (q.packet i) q.Y
      (q.velocity.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub q.background)
      (S i) (hS i).1 Z (q.measurable.mono_set hsub) (hS i).2.2.2
  refine ⟨{
    S := S
    P := q.P
    Y := q.Y
    W := q.W
    old := q.prior
    moved := q.prior
    incoming := fun i => q.P i (ends p i)
    nn := hH
    packed := pk
    schedule := sch
    step := hs.1
    radius := hr
    mass := hm
    nonneg := fun i => (hS i).1
    sample := ?_
    samples := fun i => (hS i).2.2.2
    driftBound := q.drift.mono (fun _ h => h.trans hb)
    residual := fun i => (hv i).enlarge (p i).pos.le (hS i).1 hd
    speed := fun i => ⟨C,hc,?_⟩
    displacement := ?_
    packet := ?_
    outgoing := q.outgoing
    contracted := fun i => (hS i).2.2.1
    represents := q.represents
    bounded := q.bounded
    equation := q.equation },rfl,rfl,rfl⟩
  · intro i
    have ht : A₀*span (p i) (γ*h) ≤ 1/16 :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (pow_le_pow_left₀ (p i).pos.le (hr i) 2)) ha).trans hs.2.2
    have hj := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hr i))
      (sq_nonneg D)).trans hs.2.1
    have he := sch.gap
    exact (q.slice i).sampled hg ht (hS i).2.1 (hv i) hj (inv_nonneg.mpr he.le)
      (by rw [← mul_assoc,inv_mul_cancel₀ he.ne',one_mul])
      (mul_le_of_le_one_left sch.step.le hγ)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((q.packet i).physical t ht).speed
  · intro i
    rw [sub_self,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hH sch.step.le) (hS i).1
  · intro i
    exact ((q.packet i).physical _ ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩).mono hC

end LocalPath
end SingleControl.Pulse.Cartesian
