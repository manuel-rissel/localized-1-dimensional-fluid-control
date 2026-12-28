module

public import SingleControl.CollarCutBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tracking actual signed motions on a fixed inverse branch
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

variable {w : Wall L U} {A : List (Action w f Ω)} {T κ ε D M r Hmax : ℝ} {H : Ham}
  {n : ℕ} {i j : Inlet.Fibre p t} {v : ℝ → Plane}

def BranchTracks (B : Inlet.Band p t) (i : Inlet.Fibre p t) (A : List (Action w f Ω))
    (R h M : ℝ) (x : Plane) (T ε κ : ℝ) (n : ℕ) (v : ℝ → Plane) : Prop :=
  steps A x n ∈ Ω ∧ dist (steps A x n) x ≤ M*h ∧
  OnBranch B U i R h (steps A x n) {y | dist y (v T) < ε} ∧
  ∀ k < n, Walk 1 {p | p ∈ Ω ∧ dist p x ≤ M*h ∧ OnBranch B U i R h p
    {y | κ/4 < y.2 ∧ ∀ s ∈ interval T n k, dist y (v s) < ε}}
      A (steps A x k) (steps A x (k+1))

theorem Tracks.on_branch (he : Tracks A R h M (site B i u d) T ε κ n v)
    (hr : Retained w f B K R h M) (hu : u ∈ K) (hd : d ∈ Ioc 0 (R/8)) :
    BranchTracks B i A R h M (site B i u d) T ε κ n v := by
  obtain ⟨hx,hm,hp,ht⟩ := he
  refine ⟨hx,hm,hr i u hu d hd _ hm _ hp,fun k hk => (ht k hk).mono ?_⟩
  rintro y ⟨hy,he,hq⟩
  exact ⟨hy,he,hr i u hu d hd _ he _ hq⟩

def BranchMotion (B : Inlet.Band p t) (K : Set ℝ) (j : Inlet.Fibre p t) (H : Ham)
    (D κ T ε r : ℝ) (n : ℕ) (R h M : ℝ) (A : List (Action w f Ω)) : Prop :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 (R/8), κ ≤ (position B i h u d).2 →
    ∃ v : ℝ → Plane, v 0 = position B i h u d ∧
      (∀ t, HasDerivAt v ((if B.W i u = B.W j u then r else 0) • field H (v t)) t) ∧
      (B.W i u ≠ B.W j u → ∀ t, v t = position B i h u d) ∧
      BranchTracks B i A R h M (site B i u d) T ε (min κ D) n v

theorem on_branches (a : Aligned f c θ) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hk : K ⊆ U)
    {A : List (Action (a.standard B ho hs) f Ω)}
    (he : PhysicalMotion (a.standard B ho hs) K B.W j H D κ T ε r n f R h M A)
    (hr : Retained (a.standard B ho hs) f B K R h M) :
    BranchMotion B K j H D κ T ε r n R h M A := by
  intro i u hu d hd hk'
  have hp := a.speed B ho hs i (hk hu)
  have hw := a.weight B ho hs i (hk hu)
  have hl : (a.standard B ho hs).location h (Aligned.branch θ B i u) d = position B i h u d :=
    a.location B ho hs i (hk hu) h d
  have hn := he i (Aligned.branch θ B i u) (hp.symm ▸ hu)
    (by rw [hp];exact hw) d hd (by rwa [hl])
  rw [hp,hw,hl,a.site B i (hs (hk hu))] at hn
  obtain ⟨v,h₀,hv,hi,ht⟩ := hn
  exact ⟨v,h₀,hv,hi,ht.on_branch hr hu hd⟩

theorem branch_motions (a : Aligned f c θ) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (B : Inlet.Band p t) (j : Inlet.Fibre p t) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (he : ∀ i, EqOn (B.W i) (B.W j) K ∨ ∀ t ∈ K, B.W i t ≠ B.W j t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < D) (hr : D < Hmax) (hz : ∀ x t, t ≤ D ∨ Hmax ≤ t → H x t = 0)
    (hκ : 0 < κ) (ht : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ F G : List (Leg U), ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      let run := (a.standard B ho hs).program b dom h
      BranchMotion B K j H D κ T ε 1 n R h M (F.map run) ∧
      BranchMotion B K j H D κ T ε (-1) n R h N (G.map run) := by
  let := Classical.choice (finite_branches B)
  have hn := signed_motions (a.standard B ho hs) b dom j hc hk (smooth_weight B hs)
    (fun _ hu => B.weight_ne _ (hs (hk hu))) he h hp hd hr hz hκ ht hε
  filter_upwards [hn] with n h₀
  obtain ⟨h₁,F,G,M,N,hM,hN,h₂⟩ := h₀
  refine ⟨h₁,F,G,M,N,hM,hN,?_⟩
  filter_upwards [h₂,retained_eventually a b ho hs hc hk M,retained_eventually a b ho hs hc hk N]
    with k hf hm hn
  exact ⟨on_branches a ho hs hk hf.1 hm,on_branches a ho hs hk hf.2 hn⟩

end SingleControl.CollarWave
