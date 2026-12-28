module
public import SingleControl.LastCut
public import SingleControl.ConeScalarInput
public import SingleControl.InletPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first harmonic lift is the prescribed physical normal field -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω}

abbrev normalLift [GatePair] {w : HarmonicLifts d} (j : TraceLifts w) := j.velocity.first.val 0

/-- Identification by the normal Green formula and curl. -/
theorem first_profile (p : Densities c) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w) :
    ProfileLift p (@normalLift _ _ p.gates w j) := by
  let pa : GatePair := p.gates
  refine ⟨⟨vectorEquiv ∘ Extension.field w.first.ψ,vectorEquiv.contDiff.comp
    (Extension.field_smooth w.first.smooth),j.first_ae⟩,
    ⟨j.velocity.first,rfl,j.velocity.curl_first⟩,?_⟩
  intro ψ hψ hk
  rw [← inner_ofTest Ω (Spatial.gradient ψ) (continuous_gradient hψ) (compact_gradient hk)]
  change ⟪gradTest Ω ψ hψ hk,j.velocity.first.val 0⟫_ℝ = _
  rw [j.velocity.normal_first.pair ψ hψ hk,fluxPair]
  refine Eq.trans ?_ ((p.normal_integral hd 1 0 hψ.continuous).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro y _
    simp only [zero_smul,one_smul,add_zero]
  simp [Planar.Wall.q₀]

theorem same_lift (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hd : c.Aligned d)
    {w : @HarmonicLifts p.gates _ _ d} (j : @TraceLifts p.gates _ _ d w) :
    @normalLift _ _ p.gates w j = Y :=
  (first_profile p hd j).unique hY dom

end SingleControl.Cut
