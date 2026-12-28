module

public import SingleControl.PulseVelocity
import Mathlib.Tactic.Positivity

/-!
# Simultaneous bounds for all passive packets in a train

A fixed finite list of shapes and amplitudes gives constants independent
of the cell, the grid origin and the number of mesh cells.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ C B e : ℝ} {m : ℕ} {A E : Set Plane} {f : Frame L} {u : Flow}
  {Y : Plane → Plane} {a b : ℝ → ℝ}
  {φ : Fin m → ℝ → ℝ} {ξ : Plane → ℝ} {d : ListData m}

structure Estimates (A : Set Plane) (ρ C e : ℝ) (u : Flow)
    : Prop extends PacketBounds A ρ C e u where
  speed : ∀ t ∈ Icc (e-ρ^2) e, ∀ ψ : Plane → ℝ, Stream A (u t) ψ →
    ∀ x ∈ interior A, ‖velocity ψ x‖ ≤ C

theorem Estimates.mono (h : Estimates A ρ C e u) (hρ : 0 < ρ) (hc : C ≤ B) :
    Estimates A ρ B e u := by
  refine ⟨⟨fun t ht => (h.mass t ht).trans hc,h.integrable,
    h.timeNorm.trans (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)),
    fun t ht ψ hs => (h.energy t ht ψ hs).mono hρ hc⟩,?_⟩
  exact fun t ht ψ hs x hx => (h.speed t ht ψ hs x hx).trans hc

namespace Tube
variable (T : Tube f A E δ)
include T

theorem estimates (p : Profiles b a (f.flux Y) L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ e : ℝ, ∀ u : Flow,
      ClassicalFlow A Y b e ρ u → BoundaryData f u a b e ρ → Estimates A ρ C e u := by
  obtain ⟨K,hK,hk⟩ := T.envelopes p hY
  obtain ⟨B,hB,hb⟩ := T.packet_estimates p hY
  obtain ⟨M,_,hm⟩ := T.velocity_estimate K hK
  refine ⟨max B M,hB.trans (le_max_left _ _),?_⟩
  filter_upwards [hb,hm,Ioo_mem_nhdsGT T.depth] with ρ he hv hr
  intro e u hu hw
  have h := he e u hu hw
  have hc : B ≤ max B M := le_max_left _ _
  refine ⟨⟨fun t ht => (h.mass t ht).trans hc,h.integrable,
    h.timeNorm.trans (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)),
    fun t ht ψ hs => (h.energy t ht ψ hs).mono hr.1 hc⟩,?_⟩
  exact fun t ht ψ hs x hx =>
    (hv _ _ (hk ρ hr e u hu hw t ht) hs x hx).trans (le_max_right _ _)

theorem slot_estimates (d : ListData m) (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, ∀ i : Fin n, ∀ x : ℝ,
      ∀ j : Fin m, ∀ u : Flow, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) u →
        Estimates A (d.slots x h hh (i,j)).r C (d.slots x h hh (i,j)).stop u := by
  have hall (j : Fin m) := T.estimates
    (f.profiles hY (hφ j) (hper j) (d.valid j) (d.A j)) (contDiff_const.smul hY)
  choose C hc he using hall
  refine ⟨∑ j, C j,Finset.sum_nonneg (fun j _ => hc j),?_⟩
  have ht : Tendsto (fun h : ℝ => h*(d.G+1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).mul_const (d.G+1)
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hb := eventually_all.mpr he
  obtain ⟨ε,hε,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  filter_upwards [ht.eventually (gt_mem_nhds hε),Ioo_mem_nhdsGT zero_lt_one] with h hh' h₁
  intro hh n i x j u hu
  have hp := (d.slots x h hh (i,j)).pos
  have hr : (d.slots x h hh (i,j)).r ∈ Ioo 0 ε :=
    ⟨hp,((d.radius_bounds x hh h₁.2.le (i,j)).2).trans_lt hh'⟩
  exact (hsmall hr j _ u hu.1 hu.2).mono hp
    (Finset.single_le_sum (f := C) (fun i _ => hc i) (Finset.mem_univ j))

/-- All passive estimates and the cellwise moment identity for the
same ordinary train, under classical solvability at the reference time. -/
theorem passive_train (hY : ContDiff ℝ (⊤ : ℕ∞) Y)
    (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hper : ∀ j, Function.Periodic (φ j) L)
    (hs : Solvable f A Y d φ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → (∀ x ∈ frontier A, ξ x = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ hh : 0 < h, ∀ n : ℕ, ∀ i : Fin n, ∀ x : ℝ,
      (∃ u : Fin m → Flow, ∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (u j)) ∧
      (∀ u : Fin m → Flow, (∀ j, ForSlot f A Y (φ j) (d.slots x h hh (i,j)) (u j)) →
        |moments d x h hh i A u ξ + h * d.averaged (response f Y d φ ξ) x h i| < ε*h ∧
        ∀ j, Estimates A (d.slots x h hh (i,j)).r C (d.slots x h hh (i,j)).stop (u j)) := by
  obtain ⟨C,hC,he⟩ := T.slot_estimates d hY hφ hper
  refine ⟨C,hC,fun ξ hξ hw ε hε => ?_⟩
  filter_upwards [he,T.cell_estimate hY hφ hper hξ hw hs hε] with h hb hm
  intro hh n i x
  obtain ⟨hex,hpair⟩ := hm hh n i x
  exact ⟨hex,fun u hu => ⟨hpair u hu,fun j => hb hh n i x j (u j) (hu j)⟩⟩

end Tube
end SingleControl.Pulse.Cartesian
