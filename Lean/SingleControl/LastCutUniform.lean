module
public import SingleControl.LastCutTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform passive estimates for families of allowed drifts -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


variable (g : Switched.Generator Z A)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × Plane => g.Φ p.1 p.2))


variable {C : ℝ}

/-- The fast drift is within a given integrated distance of the prescribed orbit. -/
def Tracks (D : Drift Ω) (Z : Plane → Plane) (L δ C : ℝ) :=
  ∃ e : ℝ → ℝ, NearDrift D (speed Z L) e 1 1 ∧ accumulated e 1 ≤ Real.sqrt δ * C

def Passive (Z : Plane → Plane) (L ν C δ : ℝ) (q : TestSpace Ω) (u : ℝ → Scalar Ω) :=
  ∃ D : Drift Ω, Tracks D Z L δ C ∧ (∃ W, WallPath (δ*ν) 1 D u W (fun _ _ => 0)) ∧
    u 0 = q.val

include hg in
theorem passive_family (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (q : TestSpace Ω) (hν : 0 < ν) {u : ℝ → ℝ → Scalar Ω}
    (hu : ∀ᶠ δ in 𝓝[>] 0, Passive Z L ν C δ q (u δ)) :
    Tendsto (fun δ => u δ 1) (𝓝[>] 0)
      (𝓝 ((last g dom.isOpen L hL.le).operator dom.isOpen q.val)) := by
  obtain ⟨E,hE,h⟩ := eventually_iff_exists_mem.mp hu
  choose! D hd using h
  choose! e he using (fun δ hδ => (hd δ hδ).1)
  have hn : ∀ᶠ δ in 𝓝[>] 0, NearDrift (D δ) (speed Z L) (e δ) 1 1 :=
    mem_of_superset hE (fun δ hδ => (he δ hδ).1)
  have ht : Tendsto (fun δ => accumulated (e δ) 1) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h₁ := h₀.sqrt.mul_const C
    rw [Real.sqrt_zero,zero_mul] at h₁
    refine squeeze_zero' ?_ (mem_of_superset hE fun δ hδ => (he δ hδ).2) h₁
    filter_upwards [hn] with δ hδ
    exact intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (hδ.2.mono fun _ hx => hx.1)
  apply passive_test g hg dom hZ hL q hν hn ht
  refine mem_of_superset hE ?_
  intro δ hδ
  obtain ⟨_,⟨W,hW⟩,h₀⟩ := hd δ hδ
  exact ⟨W,hW,h₀⟩

include hg in
theorem passive_uniform (dom : Domain Ω Γ) (hZ : ContDiff ℝ ∞ Z) (hL : 0 < L)
    (q : TestSpace Ω) (hν : 0 < ν) (he : 0 < ε)
    (hn : ∀ᶠ δ in 𝓝[>] 0, ∃ u, Passive Z L ν C δ q u) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ u, Passive Z L ν C δ q u →
      ‖u 1 - (last g dom.isOpen L hL.le).operator dom.isOpen q.val‖ < ε := by
  let test := fun u : ℝ → Scalar Ω =>
    ‖u 1 - (last g dom.isOpen L hL.le).operator dom.isOpen q.val‖ < ε
  have h : ∀ᶠ δ in 𝓝[>] 0, ∃ u, Passive Z L ν C δ q u ∧
      (test u → ∀ v, Passive Z L ν C δ q v → test v) := by
    filter_upwards [hn] with δ hδ
    by_cases ok : ∀ v, Passive Z L ν C δ q v → test v
    · obtain ⟨u,hu⟩ := hδ
      exact ⟨u,hu,fun _ => ok⟩
    push Not at ok
    obtain ⟨v,hv,hv'⟩ := ok
    exact ⟨v,hv,fun h => (hv' h).elim⟩
  obtain ⟨E,hE,h⟩ := eventually_iff_exists_mem.mp h
  choose! u hu using h
  have hu' : ∀ᶠ δ in 𝓝[>] 0, Passive Z L ν C δ q (u δ) :=
    mem_of_superset hE (fun δ hδ => (hu δ hδ).1)
  have ht := (passive_family g hg dom hZ hL q hν hu').eventually
    (Metric.ball_mem_nhds _ he)
  filter_upwards [hE,ht] with δ hδ hδ'
  exact (hu δ hδ).2 (by rw [dist_eq_norm] at hδ'; exact hδ')

end SingleControl.Cut
