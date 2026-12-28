module -- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Dependency.Nonsteady
public import Planar.Dependency.Torus

/-! # Nonsteadiness of the periodic profile for the three-vortex construction -/
@[expose] public noncomputable section
namespace Planar.Dependency
open Set LocalizedBoundary.Spatial FlowAnalysis ControlFoundations Planar.FourierControl
open Planar.Interior Planar.Interior.Shifts Planar.Interior.TwoDisk
open Planar.TorusCriterion
open GlobalBackgroundEvolution (hasDerivAt_timeDerivative)
open scoped ContDiff
local notation "χ" => Complex.equivRealProdCLM
set_option maxHeartbeats 1300000

variable {O : Set Plane} {m n : ℂ} {b R L a : ℝ} {A M C : Plane → Plane}

/-- Inside an injective chart, the torus projection of convection agrees
pointwise with the negative initial time derivative of the rotating pair. -/
theorem periodic_reaction (ho : Flat O) (h : Setup O m n b R L 1 1 A M C) :
    EqOn (B (wrap h.whole)).val (reaction (M+C)) O := by
  obtain ⟨Y,hj,he⟩ := moving ho h.geo.large h.inside h.pair
  let U := wrap h.outer
  have hU := ho.rep h.outer
  have hY := he 0
  rw [phase_zero,rotate_one] at hY
  have hW : wrap h.whole = U + Y 0 := by
    apply (ho.rep h.whole).unique
    rw [add_assoc]
    exact hU.add hY
  have hB : B U = 0 := hU.steady ho.isOpen (wrap_sol h.outer) h.first
  have hB' := hY.steady ho.isOpen (hY.sol ho (h.pair.mono h.inside)) h.steady_pair
  have heq := moving_equation ho h.geo.large h.inside h.pair
    (h.rigid.congr (hU.eq.mono h.inside)) (wrap_sol h.outer) hj he 0
  have mx := congrArg Neg.neg heq
  rw [neg_neg] at mx
  rw [hW,B_sum,hB,hB',zero_add,add_zero,← mx]
  intro x hx
  have hd := hasDerivAt_timeDerivative (fun t => (Y t).val) hj 0 x
  have he' : (fun t => (Y t).val x) = fun t => turning (M+C) t x :=
    funext fun t => (he t).eq hx
  rw [he'] at hd
  have hv := hd.unique (hasDerivAt_timeDerivative (turning (M+C))
    (rotate_phase_smooth h.pair.smooth 0) 0 x)
  rw [reaction,Pi.smul_apply,neg_one_smul,← hv]
  rfl

/-- The actual periodized profile has nonzero projected convection,
with the value asserted for the three-vortex construction at its intermediate centre. -/
theorem repeated_nonsteady (ha : 0 < a) (hs : 10*a < 1) :
    (B (ScalarForcing.repeated 0 ha 0)).val (Profile.c a) = -Profile.c a ∧
      B (ScalarForcing.repeated 0 ha 0) ≠ 0 := by
  have h := cell_setup ha
  obtain ⟨ho,hi,_⟩ := cell_chart 0 ha hs
  have hflat : Flat (Shifts.disk 0 (3*a)) := ⟨ho,hi⟩
  have he : wrap h.whole = ScalarForcing.repeated 0 ha 0 := by
    apply Subtype.ext
    have h0 : TranslatedInteractions.translate (0:Plane) (cell a) = cell a :=
      funext fun x => by simp [TranslatedInteractions.translate]
    have hp := (repeated_cell (0:Plane) ha).symm
    rw [h0] at hp
    exact hp
  rw [← he]
  have hc := (periodic_reaction hflat h (centre_inside h)).trans (reaction_centre h)
  refine ⟨hc,fun hz => ?_⟩
  rw [hz] at hc
  exact neg_ne_zero.mpr (centre_ne_zero h) hc.symm

end Planar.Dependency
