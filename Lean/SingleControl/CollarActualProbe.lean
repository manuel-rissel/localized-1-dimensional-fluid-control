module

public import SingleControl.CollarActualCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Passage through all the probe legs, including reverse traversal
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {ho : IsOpen U} {hs : U ⊆ Ioo B.low B.high}
  {a : Aligned f c θ} {P : Projection (a.standard B ho hs) z f R}

def ProbeTest (dom : Domain Ω Γ) (B : Inlet.Band p t) (U K : Set ℝ) (b : Coeff I)
    (R h C M T ε σ : ℝ) : Prop :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 σ, ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
  ∀ κ > 0, ∀ J, PacketCut.Across (vectors dom B i u b) y T κ ε J →
    let q := walk dom p h (times T b) x
    traces dom p h Ω (times T b) x ∧ dist q (site B i u d) ≤ M*h ∧
      OnBranch B U i R h q {z | J z}

theorem probe_test (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (b : Coeff I) (T : ℝ) (he : 0 < ε) (C : ℝ) :
    ∃ M ≥ C, ∃ σ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ProbeTest dom B U K b R h C M T ε σ := by
  let M := travel dom p (times T b) + C
  have hM : C ≤ M := le_add_of_nonneg_left (travel_nonneg _ _ _)
  obtain ⟨z,P,hz,hP⟩ := anchors a band ho hs hc hk M
  obtain ⟨ρ,hρ,ht⟩ := probe_expansion band hz hk dom T b P he
  refine ⟨M,hM,min (ρ/2) (R/8),lt_min (half_pos hρ) (by linarith [band.positive]),?_⟩
  filter_upwards [hP,ht,eventually_small,below_eventually C (half_pos hρ)] with h h₀ h₁ hh hc'
  intro i u hu d hd x hx y hy κ hκ J hJ
  have h₂ := h₀ i u hu d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  have h₃ := h₁ i u hu x (approach a (hs (hk hu)) ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ hx hc')
  unfold ProbeFollows at h₃
  rw [h₂.read band (hx.trans (mul_le_mul_of_nonneg_right hM hh.1.le)) hy] at h₃
  have h₄ : traces dom p h {q | dist q (site B i u d) ≤ M*h} (times T b) x := by
    apply traces_mono (traces_distance dom p (times T b) hh.1 x)
    intro q hq
    change _ ≤ (_ + C) * h
    rw [add_mul]
    exact (dist_triangle _ x _).trans (add_le_add hq hx)
  have h₅ : traces dom p h Ω (times T b) x := by
    apply traces_mono (traces_inter h₄ h₃.1)
    rintro q ⟨hq,v,hv,hq'⟩
    exact (P.side band hh.1 (h₂.shell_mem _ hq)).mpr (hκ.trans (hJ.1 v hv _ hq').1)
  exact ⟨h₅,traces_end h₄,(h₂.chart _ (traces_end h₅) (traces_end h₄) _).mpr (hJ.2 _ h₃.2)⟩

/-- The forward physical field is the negative of the backward probe field. -/
def advance {F : Finset (Probe I)} (b : ↥F → ℝ) : Coeff I :=
  Finset.univ.toList.map fun k => (k.val,-b k)

def retreat {F : Finset (Probe I)} (b : ↥F → ℝ) : Coeff I :=
  Finset.univ.toList.reverse.map fun k => (k.val,b k)

theorem vectors_advance (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (u : ℝ) (b : ↥F → ℝ) :
    vectors dom B i u (advance b) = PacketCut.Probe (inputs dom B F) b i u := by
  simp only [vectors,advance,PacketCut.Probe,List.map_map,Function.comp_def,neg_neg,inputs]

theorem vectors_retreat (dom : Domain Ω Γ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (u : ℝ) (b : ↥F → ℝ) :
    vectors dom B i u (retreat b) = PacketCut.undo (PacketCut.Probe (inputs dom B F) b i u) := by
  simp only [vectors,retreat,PacketCut.Probe,PacketCut.undo,List.map_map,List.map_reverse,
    Function.comp_def,neg_smul,inputs]

end SingleControl.CollarWave
