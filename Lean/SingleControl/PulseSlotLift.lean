module

public import SingleControl.PulseSlotBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Construction of the lifted balance on every pulse and preceding gap
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 1150000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ C M B X₀ A₀ : ℝ} {dom : Domain (interior A) Γ}
  {Q : ι → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : ι → ℝ → H (interior A)} {a : ℝ → ℝ} {V H₀ D₀ : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Flow} {z ψ : Scalar (interior A)}

def allowance {Ω : Set Plane} (dom : Domain Ω Γ) (z : Scalar Ω) (V D₀ : H Ω)
    (A₀ B C T X₀ : ℝ) :=
  max 0 (max (factor dom A₀ B) (max (A₀*‖z‖)
    (max (forceBudget D₀ A₀ T X₀) (chargeBudget dom z V A₀ B C T X₀))))

theorem Material.slice_exists (d : Material dom p T A₀ B M W Q V a F D P L z D₀)
    (hs : Isolated p i g) (hp : Packed T Δ p)
    (hq : TimePacket dom (p i).r C (p i).stop (Q i) u)
    (hl : MemLp (L i) 2 (volume.restrict (Flux.times (p i).stop (p i).r)))
    (hr : (p i).r ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ A₀)
    (hb : (p i).bound ≤ X₀) (hx : (∫ t in Icc 0 T, ‖F t‖^2) ≤ X₀) :
    Nonempty (Slice dom (p i) g (allowance dom z V D₀ A₀ B C T X₀)
      (remainder p Q W) (Q i) (fun t => a t • V)) := by
  let s := p i
  let R := allowance dom z V D₀ A₀ B C T X₀
  have hR : 0 ≤ R := le_max_left _ _
  have h₁ : factor dom A₀ B ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : A₀*‖z‖ ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : forceBudget D₀ A₀ T X₀ ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h₄ : chargeBudget dom z V A₀ B C T X₀ ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  obtain ⟨H₀,hw,_⟩ := potential_weak dom z
  have ht : s.stop ≤ T :=
    (slot_in_time hp i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  have hz := hs.start
  have hg := hs.gap
  have he := d.physical.passive i
  have hf := pre_continuous hz ht hg d.physical.continuity hq.cont he
  have hm' := lifted_motion hz ht hg d.physical.equation d.physical.square he hw d.smooth
  have hj := (slot_products hp d.physical.continuity hq hr hc hm d.smooth.continuous d.background).1
  have hloc := d.local_law hs hp hq hr hc hm hw h₁
  have hc' := d.smooth.continuous
  have ha' : Continuous (a ∘ shift s g) := hc'.comp (continuous_const.add continuous_id)
  let r := shift s g
  refine ⟨⟨pre s (Q i) W ∘ r,lifted s (Q i) W a z ∘ r,homGrad s (L i) D a D₀ ∘ r,
    liftedFlux s (Q i) V F D P (L i) a H₀ ∘ r,bodyLift F a D₀ ∘ r,
    fun t => charge dom z V A₀ B C (s.signal (r t)),?_,
    ⟨hR,?_,hf,?_,hm'.1,?_,hloc.mono (fun _ h => h.1),hm'.2,
      hloc.mono (fun _ h => Or.inr h.2),shift_square hz ht (body_square d.force hc' D₀),
      (force_budget hz ht hg d.force hc' D₀ d.amplitude hx).trans h₃,shift_square hz ht hj,?_,
      fun _ _ => charge_nonneg _ _ _ ha d.lift.nonneg _ _,
      (charge_budget hz ht hg ha d.lift.nonneg hb).trans h₄⟩⟩⟩
  · intro t h
    exact hs.agrees (R := fun j => Flux.passive (p j) (Q j) V-L j) hp he W
      ⟨lt_add_of_pos_right _ h.1,(add_lt_add_right h.2 _).trans_eq Slice.stop_eq⟩
  · exact hf.sub (ha'.smul continuous_const).continuousOn
  · intro t h
    change ‖pre s (Q i) W (r t) - (pre s (Q i) W (r t) - a (r t) • z)‖ ≤ R
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right
      (d.amplitude _ (Icc_subset_Icc hz ht (shift_into s g h))) (norm_nonneg _)).trans h₂
  · have hd : MemLp (fun t => a t • D₀) 2 (time T) :=
      (hc'.smul (continuous_const (y := D₀))).continuousOn.memLp_of_subset_isCompact
        isCompact_Icc measurableSet_Icc (Subset.refl _)
    exact shift_square hz ht ((d.diff.sub (extend_square (s := s) hl T)).sub hd)
  · have he : Continuous (s.signal ∘ r) :=
      s.smooth.continuous.comp (continuous_const.add continuous_id)
    exact (continuous_const.add (continuous_const.mul he.norm)).integrableOn_Icc

end SingleControl.Pulse.Cartesian.SlotEnergy
