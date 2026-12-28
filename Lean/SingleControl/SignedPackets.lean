module
public import SingleControl.SignedWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From class packets to localized saturation -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ}


variable {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}


open SingleControl.Separate SingleControl.Inlet
variable {I : Set ℝ} {l₀ r₀ α β : ℝ}

/-- The remaining packet statement on one band. The conclusion concerns a
single test with arbitrary smooth compact support on one branch. Only
membership of the actual compensated trace in Available is requested. -/
def Packets (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (B : Band p t) : Prop :=
  ∀ (I : Set ℝ) (L : Finset (Probe I)),
    (∀ k ∈ L, Probe.permitted p (traces dom p Y) k) →
    ∀ l r, l < r → Ioo l r ⊆ Ioo B.low B.high →
    (∀ i j, EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ u ∈ Ioo l r, B.W i u ≠ B.W j u) →
    (∀ i j, ∀ u ∈ Ioo l r, ∀ w ∈ Ioo l r,
      B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u ↔
      B.Tied i j (Separate.Y dom p) (Separate.V dom p) L w) →
    ∀ v ∈ Ioo l r, ∀ i, ∃ a b, v ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B.a i '' Ioo a b →
      ∃ f, Inlet.Trace c f ∧ Available dom c Y p.u f ∧
        (∀ s, p.u s ∉ Ioo a b → f s = 0) ∧ ∀ j, ∀ u ∈ Ioo a b,
          (B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u → f (B.a j u) = φ (B.a i u)) ∧
          (¬ B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u → f (B.a j u) = 0)

theorem Packets.base {B : Band p t} (h : Packets dom p Y B) :
    BasePackets B (Separate.Y dom p) (traces dom p Y) := by
  intro l r hl hi hw hs v hv i
  let L : Finset (Probe ∅) := ∅
  have ht (j k : Fibre p t) (u : ℝ) :
      B.Tied j k (Separate.Y dom p) (Separate.V dom p) L u ↔ baseTied B (Separate.Y dom p) j k u :=
    ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by simp [L]⟩⟩
  obtain ⟨a,b,ha,hb,hp⟩ := h ∅ L (by simp [L]) l r hl hi hw
    (fun j k u hu w hw' => (ht j k u).trans ((hs j k u hu w hw').trans (ht j k w).symm)) v hv i
  refine ⟨a,b,ha,hb,?_⟩
  intro φ hφ hc hsup
  obtain ⟨f,htr,hf,hoff,hj⟩ := hp φ hφ hc hsup
  refine ⟨f,mem_traces hf htr,hoff,?_⟩
  intro j u hu
  refine ⟨fun he => ?_,fun he => (hj j u hu).2 (mt (ht i j u).mp he)⟩
  have htie := (ht i j u).mpr he
  rw [tied_orientation (hi (hb hu)) htie,one_mul]
  exact (hj j u hu).1 htie

theorem local_of_separated {B : Band p t} (h : Packets dom p Y B)
    (i : Fibre p t) (L : Finset (Probe I)) (hp : ∀ k ∈ L, Probe.permitted p (traces dom p Y) k)
    (hl : l₀ < r₀) (hi : Ioo l₀ r₀ ⊆ Ioo B.low B.high)
    (hw : ∀ i j, EqOn (B.W i) (B.W j) (Ioo l₀ r₀) ∨ ∀ u ∈ Ioo l₀ r₀, B.W i u ≠ B.W j u)
    (hs : ∀ i j, ∀ u ∈ Ioo l₀ r₀, B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u → i = j) :
    LocalTraces dom c Y p.u := by
  have ht (j k : Fibre p t) (u) (hu : u ∈ Ioo l₀ r₀) :
      B.Tied j k (Separate.Y dom p) (Separate.V dom p) L u ↔ j = k :=
    ⟨hs j k u hu,by rintro rfl; exact ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hl
  obtain ⟨a,b,ha,hb,hp'⟩ := h I L hp l₀ r₀ hl hi hw
    (fun j k u hu w hw' => (ht j k u hu).trans (ht j k w hw').symm) v hv i
  have hi' := hb.trans hi
  refine ⟨B.a i '' Ioo a b,branch_open B hi' i,⟨_,mem_image_of_mem _ ha⟩,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact positive_preimage p (B.positive.trans (hi' hu).1) (B.right u (hi' hu) i)
  intro φ hφ hc hsup
  obtain ⟨f,_,hf,hoff,hj⟩ := hp' φ hφ hc hsup
  suffices he : f = φ by rwa [← he]
  funext y
  by_cases hy : y ∈ B.a i '' Ioo a b
  · obtain ⟨u,hu,rfl⟩ := hy
    exact (hj i u hu).1 ((ht i i u (hb hu)).mpr rfl)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsup h))]
  by_cases h : p.u y ∈ Ioo a b
  · obtain ⟨j,hj'⟩ := B.cover _ (hi' h) y rfl
    have hn : i ≠ j := by rintro rfl; exact hy ⟨_,h,hj'⟩
    exact hj' ▸ (hj j _ h).2 (mt (ht i j _ (hb h)).mp hn)
  exact hoff y h

theorem Packets.local_traces {B : Band p t} (h : Packets dom p Y B) (i : Fibre p t) :
    LocalTraces dom c Y p.u := by
  let A := traces dom p Y
  obtain ⟨u,v,_,hi,l,r,hl,hs,L,hp,he⟩ := permitted_separation dom B A
    (fun _ hf _ hg => A.add_mem hf hg) A.zero_mem h.base
  exact local_of_separated h i L hp hl (hs.trans hi)
    (fun j k => (he j k).1) (fun j k => (he j k).2)

theorem boundary_of_packets
    (h : ∀ Ω Γ : Set Plane, ∀ dom : Domain Ω Γ, ∀ c : Arcs Ω Γ, ∀ p : Densities c,
      ∀ Y : H Ω, ProfileLift p Y → ∀ t : ℝ, ∀ B : Band p t, Packets dom p Y B) :
    Wall.BoundaryStatement := by
  apply boundary_of_local_traces
  intro Ω Γ dom c p Y hY
  obtain ⟨t,B,i,_⟩ := populated_band p
  exact (h Ω Γ dom c p Y hY t B).local_traces i

end SingleControl.Signed
