module

public import SingleControl.PulseTracks

/-!
# Compact subsequence criterion for a common mesh
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology

theorem Tracks.uniform {S : Type} [TopologicalSpace S] [CompactSpace S]
    {X : Type} [MetricSpace X] {W : Type} {p : (ℕ → S) → S → Prop}
    {x y ε : ℝ} (hε : 0 < ε) (hp : Tracks p)
    (Q : ∀ h : ℝ, 0 < h → ℕ → S → W → Prop)
    (R : W → X) {z : S → X} (hz : Continuous z)
    (hs : ∀ (u : ℕ → S) (v : S), p u v →
      ∀ (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (N : ℕ → ℕ), (∀ n, x + N n * h n = y) →
      Tendsto h atTop (𝓝 0) →
      ∀ ω : ℕ → W, (∀ n, Q (h n) (hh n) (N n) (u n) (ω n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => R (ω (σ n))) atTop (𝓝 (z v))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (hh : 0 < h) (n : ℕ), x+n*h = y →
      ∀ s ω, Q h hh n s ω → dist (R ω) (z s) < ε := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨h,ht,hn⟩ := exists_seq_forall_of_frequently hn
  push Not at hn
  choose hh N hN u ω hq hbad using hn
  obtain ⟨v,φ,hφ,hp',hz'⟩ := (hp.and (Tracks.image hz)).subseq u
  obtain ⟨σ,hσ,ha⟩ := hs (u ∘ φ) v hp' (h ∘ φ) (fun n => hh (φ n)) (N ∘ φ)
    (fun n => hN (φ n)) ((ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop)
    (ω ∘ φ) (fun n => hq (φ n))
  have hd := ha.dist (hz'.comp hσ.tendsto_atTop)
  rw [dist_self] at hd
  obtain ⟨n,hlt⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (hbad (φ (σ n))).not_gt hlt

end SingleControl.Pulse.Cartesian
