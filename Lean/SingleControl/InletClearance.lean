module
public import SingleControl.WeightedTravel
public import Boundary.PairedEscape
public import Boundary.Wall
import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Clearance of the closed inlet, including its two endpoints -/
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


open SingleControl.Reversal

def Clears (m : OutwardLift p Y) :=
  ∀ L : ℝ, 0 < L → initial m.flow (closure Ω) L ⊆ (inlet c)ᶜ

theorem inlet_clear (hd : c.Aligned d) (w : @HarmonicLifts p.gates _ _ d)
    (L : ℝ) (hL : 0 < L) :
    letI : GatePair := p.gates
    initial (outward w) (closure Ω) L ⊆ (inlet c)ᶜ := by
  let pa : GatePair := p.gates
  obtain ⟨r,hr,h⟩ := w.inlet_exit hd.oriented d.wall_pair hd.embedded
  rintro x hx ⟨s,hs,rfl⟩
  let y := 1 + s / c.L
  have hy : y ∈ Icc (1:ℝ) 2 := by
    have h₁ := div_nonneg hs.1 c.pos.le
    have h₂ := (div_le_one c.pos).mpr hs.2
    unfold y
    constructor <;> linarith
  have he : c.inletPos y = s := by
    simp only [Arcs.inletPos,y,add_sub_cancel_left]
    field_simp [c.pos.ne']
  let t := min L r
  have ht : 0 < t := lt_min hL hr
  have hw := h y hy 0 (left_mem_Icc.mpr hr.le) t ⟨ht.le,min_le_right _ _⟩ (by simpa using ht)
  rw [neg_zero,(Pulse.secondFlow w).identity,hd.inlet _ hy,he] at hw
  exact hw (hx t ⟨ht.le,min_le_left _ _⟩)

theorem clearing_cut (dom : Domain Ω Γ) (hY : ProfileLift p Y) :
    ∃ u : OutwardLift p Y, realizes u dom ∧ Clears u := by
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
  refine ⟨⟨_,_,outward w,_,Pulse.firstFlow w,by simp,(Pulse.firstFlow w).smooth.neg,hs,outward_normal p hd w⟩,?_,inlet_clear hd w⟩
  intro ν L b hν hL hb Q hc P hp ε he
  filter_upwards [last_cut j hν hL hb hc hp he] with δ hδ
  refine ⟨hδ.1,hδ.2.1,?_⟩
  intro f hf x
  obtain ⟨⟨s,hg⟩,ha⟩ := hδ.2.2 f hf x
  exact ⟨s.z b,fun _ l => effective_segment dom hY hd j s hg hδ.1 hν hδ.2.1.le (Lp.memLp f) l,
    ha s hg⟩

end SingleControl.Cut
