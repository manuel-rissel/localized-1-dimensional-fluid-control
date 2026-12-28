module

public import SingleControl.CollarAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Executing a robust cut or excluding a lost packet in the physical domain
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


variable {m : Cut.OutwardLift p Y} {κ σ : ℝ} {J : Plane → Prop}

def CutTest (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) (B : Inlet.Band p t)
    (U K : Set ℝ) (R h C M T r ε σ : ℝ) : Prop :=
  ∀ i, ∀ u ∈ K, ∀ d ∈ Ioc 0 σ, ∀ x, dist x (site B i u d) ≤ C*h →
  ∀ y, OnBranch B U i R h x {y} →
    let field := r • B.Xtest i (Separate.Y dom p) u
    let q := m.flow.Φ (r*T*h) x
    dist q (site B i u d) ≤ M*h ∧
    (PacketCut.Lost field y T ε → x ∉ Cut.initial m.flow (closure Ω) (r*T*h)) ∧
    ∀ κ > 0, ∀ J, PacketCut.Cut field y T κ ε J →
      x ∈ Cut.initial m.flow Ω (r*T*h) ∧ OnBranch B U i R h q {z | J z}

theorem cut_test (a : Aligned f c θ) (band : Band f Ω E δ R) (ho : IsOpen U)
    (hs : U ⊆ Ioo B.low B.high) (hc : IsCompact K) (hk : K ⊆ U)
    (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y)
    (hT : 0 < T) (hr : 0 < r) (he : 0 < ε) (C : ℝ) :
    ∃ M ≥ C, ∃ σ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, CutTest dom m B U K R h C M T r ε σ := by
  let M := |r*T| * m.A + C
  have hA : 0 ≤ m.A := (norm_nonneg _).trans (m.flow.bounded 0)
  have hM : C ≤ M := le_add_of_nonneg_left (by positivity)
  obtain ⟨z,P,hz,hP⟩ := anchors a band ho hs hc hk M
  obtain ⟨ρ,hρ,ht⟩ := cut_expansion band hz hk dom hY m P T r he
  refine ⟨M,hM,min (ρ/2) (R/8),lt_min (half_pos hρ) (by linarith [band.positive]),?_⟩
  filter_upwards [hP,ht,eventually_small,below_eventually C (half_pos hρ)] with h h₀ h₁ hh hc'
  intro i u hu d hd x hx y hy
  have h₂ := h₀ i u hu d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  have h₃ := h₁ i u hu x (approach a (hs (hk hu)) ⟨hd.1,hd.2.trans (min_le_left _ _)⟩ hx hc')
  rw [h₂.read band (hx.trans (mul_le_mul_of_nonneg_right hM hh.1.le)) hy] at h₃
  have h₄ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      dist (shortPath m.flow (r*T) h x s) (site B i u d) ≤ M*h := by
    unfold M
    rw [add_mul]
    exact (dist_triangle _ x _).trans (add_le_add (short_dist m.flow _ hh.1 _ hs) hx)
  have h₅ := h₃ 1 (right_mem_Icc.mpr zero_le_one)
  have h₆ := h₄ 1 (right_mem_Icc.mpr zero_le_one)
  rw [short_end,one_smul] at h₅
  rw [short_end] at h₆
  have hp : 0 < r*T*h := mul_pos (mul_pos hr hT) hh.1
  refine ⟨h₆,?_,?_⟩
  · intro lost live
    have hn := P.closed_depth band hh.1 (live _ (right_mem_Icc.mpr hp.le)) (h₂.shell_mem _ h₆)
    exact (lost _ h₅).not_ge hn
  intro κ hκ J hJ
  have h₇ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : shortPath m.flow (r*T) h x s ∈ Ω :=
    (P.side band hh.1 (h₂.shell_mem _ (h₄ s hs))).mpr (hκ.trans (hJ.1 s hs _ (h₃ s hs)).1)
  have h₈ := h₇ 1 (right_mem_Icc.mpr zero_le_one)
  rw [short_end] at h₈
  refine ⟨?_,(h₂.chart _ h₈ h₆ _).mpr (hJ.2 _ h₅)⟩
  intro s hs
  have h₉ := h₇ (s/(r*T*h)) ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩
  rwa [shortPath,mul_div_cancel₀ _ hp.ne'] at h₉

end SingleControl.CollarWave
