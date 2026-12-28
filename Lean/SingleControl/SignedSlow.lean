module
public import SingleControl.SignedIncident
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full finite word is slow outside the enlarged height band -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.CollarWave SingleControl.Pulse.Cartesian
open WavePacket WavePacket.Word
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 600000

variable {Ω Γ E N : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {m : Cut.OutwardLift p Y}
  {r t ε δ h u d θ L R T A : ℝ} {f : Frame L} {U K H₀ I : Set ℝ}
  {B : Inlet.Band p t} {q : Window B U u} {F : Finset (Separate.Probe I)}
  {e : Persistent dom B F U} {a : Aligned f c θ} {b : CollarWave.Band f Ω E δ R}
  {W : List (Leg q.levels)} {x y : Plane}


theorem slow_leg (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : H₀ ⊆ q.levels) (l : Leg q.levels) (hl : tsupport l.a.toFun ⊆ interior H₀)
    (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      ∀ y ∈ closure Ω, dist y x ≤ r*h → ‖(q.run e a b h l).flow.Z y‖ ≤ ε*h := by
  obtain ⟨D,hD,hd⟩ := separated_patch a b hρ (hs.trans (q.sub.trans e.inside)) l.a.compact hl
  obtain ⟨M,hM,hm⟩ := q.off_patch e a b l
  have hD' := hD.1
  filter_upwards [hm,Ioo_mem_nhdsGT (div_pos hD' hr),
    Ioo_mem_nhdsGT (div_pos (mul_pos hε hD') (show 0 < M+1 by positivity))] with h hu hh hh'
  intro x hx hn hi y hy ht
  have hdh : r*h < D := by rw [mul_comm];exact (lt_div_iff₀ hr).mp hh.2
  have hmh : M*h ≤ ε*D := by linarith [(lt_div_iff₀ (by positivity)).mp hh'.2,hh.1]
  refine (hu y hy D hD ?_).trans ((div_le_iff₀ hD').mpr ?_)
  · intro i v hv
    linarith [hd x hx hn hi i v hv,dist_triangle x y (c.ξ (B.a i v)),dist_comm y x]
  nlinarith [mul_le_mul_of_nonneg_right hmh hh.1.le]

theorem slow_program (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
    (b : CollarWave.Band f Ω E δ R) {ρ : ℝ} (hρ : 0 < ρ)
    {W : List (Leg q.levels)} (hs : H₀ ⊆ q.levels) (hw : Covers W H₀) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ closure Ω, x ∉ inlet c → ¬ Incident B H₀ ρ x →
      ∀ v ∈ (W.map (q.run e a b h)).reverse, ∀ y ∈ closure Ω,
        dist y x ≤ r*h → ‖v.flow.Z y‖ ≤ ε*h := by
  classical
  have hh := (W.toFinset.finite_toSet.eventually_all).mpr fun l hl =>
    slow_leg q e a b hρ hs l (hw _ (List.mem_toFinset.mp hl)) hr hε
  filter_upwards [hh] with h hu
  intro x hx hn hi v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
  exact hu _ (List.mem_toFinset.mpr hl) _ hx hn hi

end SingleControl.Signed
