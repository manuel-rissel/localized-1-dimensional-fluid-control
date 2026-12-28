module
public import SingleControl.LastCutUnique

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One fixed outward field for all effective final cuts -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}
local notation "μ" => volume.restrict Ω


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


structure OutwardLift (p : Densities c) (Y : H Ω) where
  Z : Plane → Plane
  A : ℝ
  flow : Switched.Generator Z A
  stream : Plane → ℝ
  inward : Extension.Flow (closure Ω) stream
  inward_eq : inward.Z = -Z
  smooth : ContDiff ℝ ∞ Z
  signed : ⇑Y =ᵐ[μ] fun x => -vector (Z x)
  normal : ∀ s ∈ Ioo 0 c.L, ⟪vector (Z (c.ξ s)),c.n s⟫_ℝ = p.u s

theorem OutwardLift.patch (u : OutwardLift p Y) (dom : Domain Ω Γ)
    {U : Set Plane} (hu : IsOpen U) {y : ℝ} (hy : y ∈ Ioo 0 c.L) (hy' : c.ξ y ∈ U) :
    ∃ E : Set Plane, IsOpen E ∧ closure E ⊆ U ∧ (frontier Ω ∩ E).Nonempty ∧
      ∀ x ∈ frontier Ω ∩ closure E, Outward Ω u.Z x :=
  outward_patch p dom u.smooth.continuous hu hy hy' (u.normal _ hy)

def realizes (u : OutwardLift p Y) (dom : Domain Ω Γ) :=
  ∀ ν L b : ℝ, 0 < ν → ∀ hL : 0 < L, 0 < b →
  ∀ Q : Set (Scalar Ω), IsCompact Q →
  ∀ P : Set (Reset.Drive Ω b), IsCompact P →
  ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < b ∧
    ∀ f ∈ P, ∀ x : X Ω, ∃ z : Scalar Ω,
      (∀ K, ∀ l : VelocityInterpolation Ω K, Effective dom ν L b δ Y x (⇑f) l z) ∧
      ∀ q ∈ Q, ‖curl Ω x-q‖ ≤ ε/3 →
        ‖z - (last u.flow dom.isOpen L hL.le).operator dom.isOpen q‖ < ε

/-- A smooth negative pulse of the prescribed normal profile with
zero effective vorticity trace. The same field is used in the
geometric cut and the nonlinear effective equation. -/
theorem effective_cut (dom : Domain Ω Γ) (hY : ProfileLift p Y) :
    ∃ u : OutwardLift p Y, realizes u dom := by
  let pa : GatePair := p.gates
  obtain ⟨d,hd⟩ := c.aligned_chart dom
  have h := domain_whole_wall dom
  obtain ⟨w⟩ := h.harmonic_lifts h.dirichlet_solver hd.oriented hd.embedded
  obtain ⟨j⟩ := w.trace_lifts h hd.oriented
  have hs : ⇑Y =ᵐ[μ] fun x => -vector (outwardField w x) := by
    rw [← same_lift dom hY hd j]
    filter_upwards [j.first_ae,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
    change j.velocity.first.val 0 x = _
    rw [hx,outwardField,Pi.neg_apply,(Pulse.firstFlow w).agree _ (subset_closure hx'),
      show vector (-Extension.field w.first.ψ x) = -vector (Extension.field w.first.ψ x)
        from map_neg vectorEquiv _,neg_neg]
  refine ⟨⟨_,_,outward w,_,Pulse.firstFlow w,by simp,(Pulse.firstFlow w).smooth.neg,hs,outward_normal p hd w⟩,?_⟩
  intro ν L b hν hL hb Q hc P hp ε he
  filter_upwards [last_cut j hν hL hb hc hp he] with δ hδ
  refine ⟨hδ.1,hδ.2.1,?_⟩
  intro f hf x
  obtain ⟨⟨s,hg⟩,ha⟩ := hδ.2.2 f hf x
  exact ⟨s.z b,fun _ l => effective_segment dom hY hd j s hg hδ.1 hν hδ.2.1.le (Lp.memLp f) l,
    ha s hg⟩

end SingleControl.Cut
