module
public import SingleControl.AppendixWallBudget

/-! # Energy control of every slot for general smooth wall data -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough SingleControl.Pulse.Cartesian.SlotEnergy
open Planar.FreeControl (Trace)

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ C M B R X₀ : ℝ} {dom : Domain (interior A) Γ}
  {Q : ι → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : ι → ℝ → H (interior A)} {a : ℝ → ℝ} {V : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Flow} {z : Trace (interior A)}

def quota {Ω : Set Plane} (dom : Domain Ω Γ) (V : H Ω) (B C T X : ℝ) :=
  max 0 (max (B * ‖recover dom‖) (max B (max X (budget dom V B C T X))))

theorem Balance.slice (d : Balance dom p T B M W Q V a F D P L z)
    (hs : Isolated p i g) (hp : Packed T Δ p)
    (hq : TimePacket dom (p i).r C (p i).stop (Q i) u)
    (hl : MemLp (L i) 2 (volume.restrict (Flux.times (p i).stop (p i).r)))
    (hr : (p i).r ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ B)
    (hb : (p i).bound ≤ X₀) (hx : (∫ t in Icc 0 T, ‖background z F t‖^2) ≤ X₀) :
    Nonempty (Slice dom (p i) g (quota dom V B C T X₀)
      (remainder p Q W) (Q i) (fun t => a t • V)) := by
  let s := p i
  let R := quota dom V B C T X₀
  have hR : 0 ≤ R := le_max_left _ _
  have h₁ : B * ‖recover dom‖ ≤ R := le_max_of_le_right (le_max_left _ _)
  have h₂ : B ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : X₀ ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h₄ : budget dom V B C T X₀ ≤ R :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have ht : s.stop ≤ T :=
    (slot_in_time hp i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  have hz := hs.start
  have hg := hs.gap
  have he := d.physical.passive i
  have hf := pre_continuous hz ht hg d.physical.continuity hq.cont he
  have hm' := balance_flux hz ht hg d.physical.equation d.physical.square he d.valid
  have hj := (slot_products hp d.physical.continuity hq hr hc hm d.control d.bound).1
  have hloc := d.local_law hs hp hq hr hc hm h₁
  have hu := background_square d.valid d.force
  have hu₁ : IntegrableOn (fun t => ‖background z F t‖^2) (Icc 0 T) :=
    hu.integrable_norm_pow (by norm_num)
  let r := shift s g
  refine ⟨⟨pre s (Q i) W ∘ r,(pre s (Q i) W-z.g) ∘ r,(diffusion s (L i) D-z.grad) ∘ r,
    shiftedFlux s (Q i) V F D P (L i) z ∘ r,background z F ∘ r,
    fun t => cost dom V B C (s.signal (r t)),?_,
    ⟨hR,?_,hf,?_,hm'.1,?_,hloc.mono (fun _ h => h.1),hm'.2,
      hloc.mono (fun _ h => Or.inr h.2),shift_square hz ht hu,
      (short_integral (f := fun t => ‖background z F t‖^2) hz ht hg
        hu₁ (fun _ => sq_nonneg _)).trans (hx.trans h₃),
      shift_square hz ht hj,?_,fun _ _ => cost_nonneg _ _ ha _ _,
      (bound_budget hz ht hg ha hb).trans h₄⟩⟩⟩
  · intro t h
    exact hs.agrees (R := fun j => Flux.passive (p j) (Q j) V-L j) hp he W
      ⟨lt_add_of_pos_right _ h.1,(add_lt_add_right h.2 _).trans_eq Slice.stop_eq⟩
  · exact hf.sub (shift_continuous hz ht d.valid.value)
  · intro t h
    change ‖pre s (Q i) W (r t) - (pre s (Q i) W (r t) - z.g (r t))‖ ≤ R
    rw [sub_sub_cancel]
    exact (d.value _ (Icc_subset_Icc hz ht (shift_into s g h))).trans h₂
  · have hd : MemLp z.grad 2 (time T) :=
      d.valid.gradient.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
    exact shift_square hz ht ((d.diff.sub (extend_square (s := s) hl T)).sub hd)
  · have he : Continuous (s.signal ∘ r) :=
      s.smooth.continuous.comp (continuous_const.add continuous_id)
    exact (continuous_const.add (continuous_const.mul he.norm)).integrableOn_Icc

variable {m n : ℕ} {d : ListData m} {x h : ℝ} {hh : 0 < h}
  {Q : Fin n × Fin m → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : Fin n × Fin m → ℝ → H (interior A)} {a : ℝ → ℝ} {V H₀ D₀ : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Fin n × Fin m → Flow} {z : Trace (interior A)}

theorem Balance.slices
    (v : Balance dom (d.slots (n := n) x h hh) T B M W Q V a F D P L z)
    (hf : d.Fine h) (hx : 0 ≤ x) (ht : x+n*h ≤ T)
    (hp : ∀ i, TimePacket dom (d.slots x h hh i).r C (d.slots x h hh i).stop (Q i) (u i))
    (hl : ∀ i, MemLp (L i) 2 (volume.restrict (Flux.times (d.slots x h hh i).stop
      (d.slots x h hh i).r)))
    (hc : 0 ≤ C) (hm : 0 ≤ M) (ha : 0 ≤ B) (hb : d.coefficient ≤ X₀)
    (hF : (∫ t in Icc 0 T, ‖background z F t‖^2) ≤ X₀) :
    Nonempty (∀ i, Slice dom (d.slots x h hh i) (lag m*h)
      (quota dom V B C T X₀)
      (remainder (d.slots x h hh) Q W) (Q i) (fun t => a t • V)) := by
  have hp' := d.packed (Δ := T) hh hf hx (by simpa using hx) ht
  have hs := scheduled d hh hf hx ht
  have hspacing : ListData.spacing m h ≤ 1 := by
    unfold ListData.spacing
    rw [div_le_iff₀ (by positivity)]
    linarith [hf.1,Nat.cast_nonneg (α := ℝ) m]
  refine ⟨fun i => Classical.choice (v.slice
    (Isolated.of_schedule hs i) hp' (hp i) (hl i) ?_ hc hm ha ?_ hF)⟩
  · nlinarith [d.duration x hh hf i]
  · exact (d.slot_bound x hh hf.1 i).trans ((mul_le_of_le_one_left d.coeff_nonneg hf.1).trans hb)

end SingleControl.AppendixWall
