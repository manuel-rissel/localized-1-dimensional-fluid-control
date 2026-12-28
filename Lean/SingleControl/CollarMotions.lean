module

public import SingleControl.CollarTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Physical motions on equal weights and identity on all other branches
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 1100000

open WavePacket WavePacket.Word Real SingleControl.Cone.Rough

variable {L R δ h d : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {z : Scale L} {l : Leg U}

variable {K : Set ℝ} {κ ε T c D Hmax : ℝ} {n : ℕ} {W : List (Leg U)}
  {J : Type} {weights : J → ℝ → ℝ} {i₀ : J} {H : Ham}

theorem uniform_transfer (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (hc : IsCompact K) (hu : K ⊆ U) (W : List (Leg U)) (hn : 0 < n)
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, w.q s ∈ K → ∀ d ∈ Ioc 0 (R/8),
    ∀ T : ℝ, ∀ u : ℝ → Plane, u 0 = w.location h s d →
      TracksPath (w.frozen s) W T (ε/2) κ n u →
      Tracks (W.map (w.program b dom h)) R h M (f.chart s d) T ε κ n u := by
  obtain ⟨V,ho,hv,hs,hv'⟩ := exists_open_between_and_isCompact_closure hc w.op hu
  obtain ⟨z,hz,hw⟩ := w.word_scale hv' hs W
  obtain ⟨P⟩ := projection_exists b w z
  obtain ⟨N,hN,hr⟩ := w.ready P b dom hw
  let M := budget N (W.length*n) 0
  have ht : Tendsto (fun h => M*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul M
  have hi : 0 < min (ε/2) (κ/4) := by positivity
  have hk : w.Matches z K := fun s ht => hz s (subset_closure (hv ht))
  have he := exact_eventually P b hc ho hv (subset_closure.trans hs)
    (fun s ht => hz s (subset_closure ht)) M
  refine ⟨M,le_budget hN _ 0,?_⟩
  filter_upwards [hr,he,room_eventually P b M (half_pos hκ),ht.eventually (gt_mem_nhds hi),
    eventually_small] with h ha h₁ hm h₂ hh
  intro s hs d hd T u hu htr
  obtain ⟨hx,hi,_,_⟩ := incident P b hk hs hd h
  exact transfer b hh.1 hN hκ hn ha hk h₁ h₂ hs hd (hm _ hx hi) hu htr

/-- The index i is any branch whose weight is the one at the actual
incident label. Equality and inequality of weights are evaluated before
the first leg, with no further freezing of the fast angular variable. -/
def PhysicalMotion (w : Wall L U) (K : Set ℝ) (weights : J → ℝ → ℝ)
    (i₀ : J) (H : Ham) (D κ T ε c : ℝ) (n : ℕ) (f : Frame L) (R h M : ℝ)
    (A : List (Action w f Ω)) : Prop :=
  ∀ i s, w.q s ∈ K → w.weight s = weights i (w.q s) →
  ∀ d ∈ Ioc 0 (R/8), κ ≤ (w.location h s d).2 →
  ∃ u : ℝ → Plane, u 0 = w.location h s d ∧
    (∀ t, HasDerivAt u ((if w.weight s = weights i₀ (w.q s) then c else 0) • field H (u t)) t) ∧
    (w.weight s ≠ weights i₀ (w.q s) → ∀ t, u t = w.location h s d) ∧
    Tracks A R h M (f.chart s d) T ε (min κ D) n u

theorem physical_motion (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (hc : IsCompact K) (hu : K ⊆ U) (hn : 0 < n) (hd : 0 < D)
    (hκ : 0 < κ) (hε : 0 < ε)
    (hm : WavePacket.Motion K weights i₀ H D κ T (ε/2) c n W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      PhysicalMotion w K weights i₀ H D κ T ε c n f R h M (W.map (w.program b dom h)) := by
  obtain ⟨M,hM,he⟩ := uniform_transfer w b dom hc hu W hn (lt_min hκ hd) hε
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with h hf
  intro i s hs hw d hd hk
  obtain ⟨u,hu,hv,hi,ht⟩ := hm i _ hs _ hk
  rw [← hw] at hv hi ht
  exact ⟨u,hu,hv,hi,hf _ hs _ hd _ _ hu ht⟩

theorem signed_motions [Fintype J] (w : Wall L U) (b : Band f Ω E δ R)
    (dom : Domain Ω Γ) (i₀ : J) (hk : IsCompact K) (hs : K ⊆ U)
    (hw : ∀ i, ContDiffOn ℝ ∞ (weights i) U) (hn : ∀ t ∈ K, weights i₀ t ≠ 0)
    (he : ∀ i, EqOn (weights i) (weights i₀) K ∨ ∀ t ∈ K, weights i t ≠ weights i₀ t)
    (h : Smooth H) (hp : Function.Periodic H (2 * Real.pi))
    (hd : 0 < D) (hr : D < Hmax) (hz : ∀ x t, t ≤ D ∨ Hmax ≤ t → H x t = 0)
    (hκ : 0 < κ) (ht : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ F B : List (Leg U), ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      PhysicalMotion w K weights i₀ H D κ T ε 1 n f R h M (F.map (w.program b dom h)) ∧
      PhysicalMotion w K weights i₀ H D κ T ε (-1) n f R h N (B.map (w.program b dom h)) := by
  filter_upwards [WavePacket.two_directions i₀ w.op hk hs hw hn he h hp hd hr hz hκ ht
    (half_pos hε)] with n ht'
  obtain ⟨hn',F,B,hf,hb⟩ := ht'
  obtain ⟨M,hM,hm⟩ := physical_motion w b dom hk hs hn' hd hκ hε hf
  obtain ⟨N,hN,h₁⟩ := physical_motion w b dom hk hs hn' hd hκ hε hb
  exact ⟨hn',F,B,M,N,hM,hN,hm.and h₁⟩

end SingleControl.CollarWave
