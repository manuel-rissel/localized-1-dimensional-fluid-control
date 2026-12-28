module

public import SingleControl.CollarSurvive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Physical survivors satisfy the symmetric tests of the cut model
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1000000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {w : Wall L U} {C M N ε : ℝ} {W : List (Leg U)} {z : Scale L}

/-- Any orbit surviving in the closed domain and avoiding the inlet
satisfies the symmetric leg error model. There is no a priori lower
bound on its scaled distance from the wall. -/
def SurvivorTest (B : Inlet.Band p t) (K : Set ℝ) (R h C M ε : ℝ)
    (W : List (Leg U)) (A : List (Action w f Ω)) :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ rev x', Walk (orientation rev) (closure Ω \ c.ξ '' Ioo 0 c.L)
      (physicalOrder rev A) x x' →
    Walk (orientation rev) {q | q ∈ Ω ∧ dist q (site B i u d) ≤ M*h ∧
      OnBranch B U i R h q univ} (physicalOrder rev A) x x' ∧
    OnBranch B U i R h x' {v | PacketCut.Jumps (B.W i u,u) ε (modelOrder rev W) y v}

theorem survivor_of_ready (a : Aligned f c θ) (b : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U) (P : Projection (a.standard B ho hs) z f R)
    (hz : (a.standard B ho hs).Matches z K) (hh : 0 < h) (hN : 0 ≤ N)
    {A : Leg U → Action (a.standard B ho hs) f Ω} (ha : Ready P h N A W)
    (hm : M = (W.length:ℝ)*N+C)
    (he : Exact P Ω K h M) (hr : Retained (a.standard B ho hs) f B K R h M)
    (hj : ∀ l ∈ W, JumpReady P N M ε h Ω l)
    (hroom : ∀ x ∈ Ω, x ∈ inner f (R/8) → Room P Ω h x 1 M)
    (hi : ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8),
      ∀ x ∈ closure Ω \ c.ξ '' Ioo 0 c.L, dist x (site B i u d) ≤ M*h → x ∈ Ω) :
    SurvivorTest B K R h C M ε W (W.map A) := by
  intro i u hu d hd x hx y hy rev x' hw
  have h₀ := a.speed B ho hs i (hk hu)
  have h₁ := a.weight B ho hs i (hk hu)
  obtain ⟨hx₀,hx₁,hx₂,_⟩ := incident P b hz (h₀.symm ▸ hu) hd h
  rw [a.site B i (hs (hk hu))] at hx₀ hx₁ hx₂
  rw [Wall.frozen,h₀,h₁] at hx₂
  have h₂ := ha.short hh hN rev (fun _ h => h.1) hw hx
  rw [← hm] at h₂
  have h₃ := hroom _ hx₀ hx₁
  have h₄ {q : Plane} (S : Set Plane) (hq : q ∈ closure Ω \ c.ξ '' Ioo 0 c.L)
      (h₅ : dist q (site B i u d) ≤ M*h) :=
    exact_branch a b ho hs hk P he hr (i := i) (S := S) hu hd
      (x := q) ⟨hi i _ hu d hd q hq h₅,h₃.thick _ h₅⟩ h₅
  have h₅ : P.scaled h x = y := (h₄ {y} h₂.ends.1.1 h₂.ends.1.2).mp hy
  refine ⟨h₂.mono ?_,(h₄ _ h₂.ends.2.1 h₂.ends.2.2).mpr ?_⟩
  · rintro q ⟨hq,h₆⟩
    exact ⟨hi i _ hu d hd q hq h₆,h₆,(h₄ univ hq h₆).mpr (mem_univ _)⟩
  change PacketCut.Jumps (B.W i u,u) ε _ y _
  rw [← hx₂,← h₅]
  apply surviving ha hx₀ hj rev
  apply h₂.mono
  rintro q ⟨hq,h₆⟩
  exact ⟨hq.1,h₃.thick q h₆,h₆⟩

theorem survivor_test (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (W : List (Leg U)) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ M : ℝ, C ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      SurvivorTest B K R h C M ε W (W.map ((a.standard B ho hs).program b dom h)) := by
  let w := a.standard B ho hs
  obtain ⟨V,hv,hk',hs',hc'⟩ := exists_open_between_and_isCompact_closure hc ho hk
  obtain ⟨z,hz,hw⟩ := w.word_scale hc' hs' W
  obtain ⟨P⟩ := projection_exists b w z
  obtain ⟨N,hN,ha⟩ := w.ready P b dom hw
  let M := (W.length:ℝ)*N+C
  have hM : C ≤ M := le_add_of_nonneg_left (by positivity)
  have he := exact_eventually P b hc hv hk' (subset_closure.trans hs')
    (fun _ ht => hz _ (subset_closure ht)) M
  have hw' : w.Matches z K := fun s h => hz s (subset_closure (hk' h))
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_small,ha,he,retained_eventually a b ho hs hc hk M,
    eventually_jumps P b W hN (hC.trans hM) hε,room_eventually P b M zero_lt_one,
    eventually_interior a b ho hs hc hk M] with h hh hr hx h₁ h₂ h₃ h₄
  exact survivor_of_ready a b ho hs hk P hw' hh.1 hN hr rfl hx h₁ h₂ h₃ h₄

end SingleControl.CollarWave
