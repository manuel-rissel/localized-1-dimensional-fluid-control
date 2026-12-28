module
public import SingleControl.SignedImpulse
public import SingleControl.CollarCutRun
public import SingleControl.CollarProbeFlow
public import Boundary.WallDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform interior margin at the trimmed inlet -/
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


theorem wall_derivative (dom : Domain Ω Γ) (m : Cut.OutwardLift p Y) :
    ∃ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x ∈ closure Ω, ψ x ≤ 0) ∧
      (∀ y ∈ inlet c, ψ y = 0) ∧
      ∀ y ∈ Ioo 0 c.L, fderiv ℝ ψ (c.ξ y) (m.Z (c.ξ y)) = p.u y := by
  obtain ⟨ψ,hs,_,hi,hw⟩ := dom.wall_function
  refine ⟨ψ,hs,fun x hx => le_on_closure (fun y hy => ((hi y).mp hy).le)
    hs.continuous.continuousOn continuousOn_const hx,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hw _ (c.frontier_mem dom (Or.inl hy))).1
  intro y hy
  have hh : y ∈ Icc 0 c.L ∪ Icc c.d c.e := Or.inl (Ioo_subset_Icc_self hy)
  have hy' := c.frontier_mem dom hh
  obtain ⟨ρ,hρ,h₀,hn,he,hg⟩ := c.normal y hh
  rw [← Planar.WallData.gradient_pair,(hw _ hy').2,WallDepth.wallNormal_eq dom hy' hρ h₀ hn he,
    ← hg,m.normal y hy]

theorem departure (m : Cut.OutwardLift p Y)
    {ψ : Plane → ℝ} (hs : ContDiff ℝ ∞ ψ) (hi : ∀ x ∈ closure Ω, ψ x ≤ 0)
    (hc : IsCompact E) (hv : ∀ x ∈ E, ε < fderiv ℝ ψ x (m.Z x)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Cut.initial m.flow (closure Ω) h, x ∈ E →
      ε * h ≤ -ψ x := by
  let speed (x : Plane) := fderiv ℝ ψ x (m.Z x)
  have hd : Continuous speed := (hs.continuous_fderiv (by simp)).clm_apply m.smooth.continuous
  let V := {y : ℝ × Plane | ε < speed (m.flow.Φ y.1 y.2)}
  have hV : IsOpen V := isOpen_lt continuous_const (hd.comp m.flow.joint.continuous)
  have hh : ({0} : Set ℝ) ×ˢ E ⊆ V := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s = 0 at hs
    change ε < speed (m.flow.Φ s x)
    rw [hs,m.flow.identity]
    exact hv _ hx
  obtain ⟨D,P,ho,_,hd',hp,hu⟩ := generalized_tube_lemma isCompact_singleton hc hV hh
  obtain ⟨l,hl,he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hd' (mem_singleton _)))
  filter_upwards [Ioo_mem_nhdsGT hl] with h hy
  intro x hx hx'
  let g := fun t => m.flow.Φ t x
  have hder (t : ℝ) : HasDerivAt (ψ ∘ g) (speed (g t)) t :=
    (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (m.flow.curve x t)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (ψ ∘ g) (speed ∘ g) hy.1
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have ht' : t ∈ D := he (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans hy.2)
  have hw : ε < speed (m.flow.Φ t x) := @hu (t,x) ⟨ht',hp hx'⟩
  simp only [Function.comp_apply,g,m.flow.identity,sub_zero] at heq
  have hi' := hi _ (hx h (right_mem_Icc.mpr hy.1.le))
  have hg := (lt_div_iff₀ hy.1).mp (hw.trans_eq heq)
  linarith

end SingleControl.Signed
