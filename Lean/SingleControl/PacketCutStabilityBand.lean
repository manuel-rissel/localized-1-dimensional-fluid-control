module
public import SingleControl.PacketCutStabilityTrace
public import SingleControl.PacketCutOne
import Mathlib.Tactic.Positivity

/-! # Uniform transfer of both cut tests to per-leg perturbations

After the signed lists and the word tolerance have been chosen, a single
smaller tolerance can be used for all elementary legs and probes. This
includes the literal inverse of each list, with the same clearance tests.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut

open WavePacket WavePacket.Word Set Filter
open scoped Topology

variable {U K : Set ℝ} {J P : Type} [Fintype J] {w : J → ℝ → ℝ}
  {j : J} {ε κ δ : ℝ}

/-- The last leg may also end with an error. The initial point may be
displaced, independently of the errors made during the list. -/
def LegTest (b : Pt) (W : List (Leg U)) (z : Pt) (κ δ : ℝ) (Q : Pt → Prop) : Prop :=
  ∀ x, dist x z ≤ δ → Restarts b δ {q | κ < q.2 ∧ dist q z ≤ 23} Q W x

theorem Levels.individual (lev : Levels U K w j) (W : List (Leg U))
    (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z Q,
      Robust (w i t,t) W z κ ε Q → LegTest (w i t,t) W z κ δ Q := by
  obtain ⟨A,hA⟩ := weight_bound lev.compact lev.inside lev.smooth
  filter_upwards [robust_restarts W A hk he] with δ hd
  exact fun i t ht => hd _ (hA i t ht)

/-- Every intermediate observation of every imperfect probe is tested. -/
def ProbeTest (L : List Pt) (z : Pt) (θ γ δ : ℝ) (Q : Pt → Prop) : Prop :=
  ∀ H, ProbeErrors θ δ L H →
    (∀ v, ProbeVisit H v → γ < (z+v).2 ∧ dist (z+v) z ≤ 2) ∧ Q (z + probeEnd H)

theorem probe_test {L : List Pt} {z : Pt} {θ γ : ℝ} {Q R : Pt → Prop}
    (h : Across L z θ γ ε Q) (hd : 0 < δ) (hs : L.length * δ ≤ ε)
    (f : ∀ y, Q y → R y) : ProbeTest L z θ γ δ R := by
  intro H hH
  obtain ⟨hv,hq⟩ := h.execute hd.le hs hH
  exact ⟨hv,f _ hq⟩

namespace Band

variable {B : Band J P} {F G : List (Leg B.U)} {a c l R d M θ : ℝ} {b : P → ℝ}

theorem One.individual (h : B.One K c l R M θ ε F)
    (lev : Levels B.U K B.w B.j) (hl : 0 < l) (ht : 0 < θ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
      LegTest (B.w i t,t) F (z + turn k) (l*θ^7/4/8) δ (fun p =>
        (i = B.j → Cut (B.X i t) p θ (1/2) ε (fun q => |q.2-1| ≤ θ*(M+1))) ∧
        (i ≠ B.j → Lost (B.X i t) p θ ε)) := by
  filter_upwards [lev.individual F (show 0 < l*θ^7/4/8 by positivity) he] with δ hf
  exact fun i t hk z hz k => hf i t hk _ _ (h i t hk z hz k)

theorem BackFirst.individual (h : B.BackFirst K l θ ε F)
    (lev : Levels B.U K B.w B.j) (hl : 0 < l) (ht : 0 < θ) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z : Pt, l*θ^7/4 ≤ z.2 →
      LegTest (B.w i t,t) (inverse F) z (l*θ^7/4/8) δ (fun y => l*θ^7/4/8 < y.2) := by
  filter_upwards [lev.individual (inverse F) (show 0 < l*θ^7/4/8 by positivity) he] with δ hf
  exact fun i t hk z hz => hf i t hk _ _ (h i t hk z hz)

variable [Fintype P]

/-- A single restart tolerance for all partial probes and every leg of
both words, across the entire closed band and all angular translates. -/
theorem Two.individual (h : B.Two K a b c l R d M θ ε F G)
    (lev : Levels B.U K B.w B.j) (hl : 0 < l) (ht : 0 < θ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z, Box c (l*θ^7) (R*θ^5) z → ∀ k : ℤ,
      LegTest (B.w i t,t) F (z + turn k) (l*θ^7/4/8) δ (fun p =>
        (¬ B.W i → Lost (a • B.X i t) p θ ε) ∧
        (B.W i → Cut (a • B.X i t) p θ (θ*d/2) ε (fun y =>
          ProbeTest (Probe B.V b i t) y θ (θ*d/2) δ (fun q =>
            LegTest (B.w i t,t) G q (θ*d/4/8) δ (B.Final θ d M ε i t))))) := by
  filter_upwards [lev.individual F (show 0 < l*θ^7/4/8 by positivity) he,
    lev.individual G (show 0 < θ*d/4/8 by positivity) he,
    small_linear (Fintype.card P) he,
    show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin] with δ hf hg hs hp
  intro i t hk z hz k
  apply hf i t hk
  apply (h i t hk z hz k).map
  intro p hp'
  refine ⟨hp'.1,fun hi => ⟨(hp'.2 hi).1,?_⟩⟩
  intro y hy
  exact probe_test ((hp'.2 hi).2 y hy) hp
    (by rw [(probe_length B.V b i t).1,mul_comm]; exact hs.le) (fun _ => hg i t hk _ _)

/-- The second inverse test retains its radius-independent depth
threshold, including upon restarting between elementary legs. -/
theorem Back.individual (h : B.Back K b d θ ε G)
    (lev : Levels B.U K B.w B.j) (ht : 0 < θ) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ t ∈ K, ∀ z : Pt, θ*d/4 ≤ z.2 →
      LegTest (B.w i t,t) (inverse G) z (θ*d/4/8) δ (fun y =>
        ProbeTest (undo (Probe B.V b i t)) y θ (θ*d/64) δ (fun q => θ*d/64 < q.2)) := by
  filter_upwards [lev.individual (inverse G) (show 0 < θ*d/4/8 by positivity) he,
    small_linear (Fintype.card P) he,
    show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin] with δ hg hs hp
  intro i t hk z hz
  apply hg i t hk
  apply (h i t hk z hz).map
  intro y hy
  exact probe_test hy hp (by rw [(probe_length B.V b i t).2,mul_comm]; exact hs.le)
    (fun _ h' => h')

end Band
end SingleControl.PacketCut
