module
public import SingleControl.SignedTraces
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bilinearity of bracket generation on the additive family -/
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


variable {X W Z : Plane → Plane}

theorem smooth_sum (hX : X ∈ AddSubmonoid.closure (seeds dom p Y)) :
    ContDiff ℝ ∞ X := by
  induction hX using AddSubmonoid.closure_induction with
  | mem _ h =>
    obtain ⟨_,B,_,rfl⟩ := h
    exact B.smooth
  | zero => exact contDiff_const
  | add _ _ _ _ hx hz => exact hx.add hz

theorem comm_right (X : Plane → Plane) (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) :
    Bracket.commutator X (W + Z) = Bracket.commutator X W + Bracket.commutator X Z := by
  funext x
  have h := ((hW.differentiable (by simp) x).hasFDerivAt.add
    (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [Bracket.commutator,h,add_apply,Pi.add_apply,map_add]
  abel

theorem comm_left (X : Plane → Plane) (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) :
    Bracket.commutator (W + Z) X = Bracket.commutator W X + Bracket.commutator Z X := by
  funext x
  have h := ((hW.differentiable (by simp) x).hasFDerivAt.add
    (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [Bracket.commutator,h,add_apply,Pi.add_apply,map_add]
  abel

theorem comm_pair (hX : X ∈ AddSubmonoid.closure (seeds dom p Y))
    (hZ : Z ∈ AddSubmonoid.closure (seeds dom p Y)) :
    Bracket.commutator X Z ∈ generated (probes dom p Y) (inlet c)ᶜ (inlet_closed c).isOpen_compl := by
  let M := generated (probes dom p Y) (inlet c)ᶜ (inlet_closed c).isOpen_compl
  induction hX using AddSubmonoid.closure_induction with
  | mem X h =>
    obtain ⟨_,B,hB,rfl⟩ := h
    induction hZ using AddSubmonoid.closure_induction with
    | mem Z hz =>
      obtain ⟨_,D,hD,rfl⟩ := hz
      exact bracket_mem B D (inlet_closed c).isOpen_compl hB hD
    | zero =>
      rw [show Bracket.commutator B.Z 0 = 0 by funext x; simp [Bracket.commutator]]
      exact M.zero_mem
    | add W Z hW hZ hW' hZ' =>
      rw [comm_right B.Z (smooth_sum hW) (smooth_sum hZ)]
      exact M.add_mem hW' hZ'
  | zero =>
    rw [show Bracket.commutator 0 Z = 0 by funext x; simp [Bracket.commutator]]
    exact M.zero_mem
  | add W V hW hV hW' hV' =>
    rw [comm_left Z (smooth_sum hW) (smooth_sum hV)]
    exact M.add_mem hW' hV'

theorem comm_smooth (hX : ContDiff ℝ ∞ X) (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (Bracket.commutator X Z) :=
  ((hZ.fderiv_right (m := ∞) (by simp)).clm_apply hX).sub
    ((hX.fderiv_right (m := ∞) (by simp)).clm_apply hZ)

theorem generated_pair {X' Z' : Plane → Plane}
    (hX : X ∈ AddSubmonoid.closure (seeds dom p Y))
    (hZ : Z ∈ AddSubmonoid.closure (seeds dom p Y))
    (hx : EqOn X X' (closure Ω)) (hz : EqOn Z Z' (closure Ω))
    (hs : ContDiff ℝ ∞ X') (ht : ContDiff ℝ ∞ Z') :
    Generated dom p Y (Bracket.commutator X' Z') := by
  have he : EqOn (Bracket.commutator X Z) (Bracket.commutator X' Z') Ω := by
    intro x h
    have hw : X =ᶠ[𝓝 x] X' := (dom.isOpen.eventually_mem h).mono fun _ h => hx (subset_closure h)
    have hv : Z =ᶠ[𝓝 x] Z' := (dom.isOpen.eventually_mem h).mono fun _ h => hz (subset_closure h)
    rw [Bracket.commutator,Bracket.commutator,hw.fderiv_eq,hv.fderiv_eq,hw.eq_of_nhds,hv.eq_of_nhds]
  have he' := he.closure (comm_smooth (smooth_sum hX) (smooth_sum hZ)).continuous
    (comm_smooth hs ht).continuous
  exact (ApproximatesOn.of_mem (comm_pair hX hZ)).congr (he'.mono inter_subset_right)

end SingleControl.Signed
