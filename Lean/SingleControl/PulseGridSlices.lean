module

public import SingleControl.PulseSlotLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# All lifted balances on an ordinary pulse schedule
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1150000

variable {A Γ : Set Plane} {m n : ℕ} {d : ListData m} {x h : ℝ} {hh : 0 < h}
  {g T Δ C M B X₀ A₀ : ℝ} {dom : Domain (interior A) Γ}
  {Q : Fin n × Fin m → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : Fin n × Fin m → ℝ → H (interior A)} {a : ℝ → ℝ} {V H₀ D₀ : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Fin n × Fin m → Flow} {z ψ : Scalar (interior A)}

theorem Material.slices
    (v : Material dom (d.slots (n := n) x h hh) T A₀ B M W Q V a F D P L z D₀)
    (hf : d.Fine h) (hx : 0 ≤ x) (ht : x+n*h ≤ T)
    (hp : ∀ i, TimePacket dom (d.slots x h hh i).r C (d.slots x h hh i).stop (Q i) (u i))
    (hl : ∀ i, MemLp (L i) 2 (volume.restrict (Flux.times (d.slots x h hh i).stop
      (d.slots x h hh i).r)))
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀) (hb : d.coefficient ≤ X₀)
    (hF : (∫ t in Icc 0 T, ‖F t‖^2) ≤ X₀) :
    Nonempty (∀ i, Slice dom (d.slots x h hh i) (lag m*h)
      (allowance dom z V D₀ A₀ B C T X₀)
      (remainder (d.slots x h hh) Q W) (Q i) (fun t => a t • V)) := by
  have hp' := d.packed (Δ := T) hh hf hx (by simpa using hx) ht
  have hs := scheduled d hh hf hx ht
  have hspacing : ListData.spacing m h ≤ 1 := by
    unfold ListData.spacing
    rw [div_le_iff₀ (by positivity)]
    linarith [hf.1,Nat.cast_nonneg (α := ℝ) m]
  refine ⟨fun i => Classical.choice (v.slice_exists
    (Isolated.of_schedule hs i) hp' (hp i) (hl i) ?_ hc hm ha ?_ hF)⟩
  · nlinarith [d.duration x hh hf i]
  · exact (d.slot_bound x hh hf.1 i).trans ((mul_le_of_le_one_left d.coeff_nonneg hf.1).trans hb)

end SingleControl.Pulse.Cartesian.SlotEnergy
