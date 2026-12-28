module
public import SingleControl.SignedBilinear

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical probes selected by the packet separation lemma -/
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


open SingleControl.Separate
variable {I : Set ℝ}

theorem level_weighted (dom : Domain Ω Γ) (p : Densities c) (q : Level I) :
    Weighted p (q.signal p) (q.lift dom p) :=
  weighted_lift dom p q

theorem level_cone (p : Densities c) (q : Level I) :
    Positive p p.u (q.signal p) ∧ Inlet.Trace c (q.signal p) :=
  ⟨⟨q.q,q.smooth.continuous.measurable,q.nonneg,fun _ => rfl⟩,q.signal_smooth p,
    fun y hy => by simp [Level.signal,p.in_off y hy]⟩

/-- These are the streams of the backward test paths. In particular a
positive physical bracket corresponds to a negative Poisson stream. -/
def stream (dom : Domain Ω Γ) (p : Densities c) : Probe I → Switched.Stream
  | .single q => q.lift dom p
  | .bracket q r _ =>
    ⟨-physicalPoisson (streams dom p q) (streams dom p r),
      (poisson_smooth (q.lift dom p).smooth (r.lift dom p).smooth).neg⟩

def motion (dom : Domain Ω Γ) (p : Densities c) (k : Probe I) :
    Extension.Flow (closure Ω) (stream dom p k).ψ :=
  (stream dom p k).extend dom.bounded.closure

theorem field_neg (ψ : Plane → ℝ) :
    Extension.field (-ψ) = -Extension.field ψ := by
  funext x
  ext <;> simp [Extension.field,fderiv_neg]

/-- The velocity generating the backward path has the opposite sign
to the field sampled by the arclength tests. -/
theorem motion_field (dom : Domain Ω Γ) (p : Densities c) (k : Probe I)
    (x) (hx : x ∈ closure Ω) :
    vector ((motion dom p k).Z x) = -Probe.field (streams dom p) k x := by
  rw [(motion dom p k).agree x hx]
  cases k with
  | single q => rw [Probe.field,Pi.neg_apply,neg_neg,Jgrad_eq]; rfl
  | bracket q r h =>
    rw [Probe.field,Jgrad_eq,stream,field_neg,Pi.neg_apply]
    ext i
    fin_cases i <;> simp [vector]

theorem motion_components (dom : Domain Ω Γ) (p : Densities c) (k : Probe I)
    {y : ℝ} (hy : y ∈ Ioo 0 c.L) :
    components c (fun x => vector ((motion dom p k).Z x)) y = -Separate.V dom p k y := by
  have hx := (c.frontier_mem dom (Or.inl (Ioo_subset_Icc_self hy))).1
  ext <;> simp [Separate.V,Probe.wall,components,motion_field dom p k _ hx]

theorem level_pair {q r : Level I} (hq : q.signal p ∈ traces dom p Y)
    (hr : r.signal p ∈ traces dom p Y)
    (h : Disjoint (tsupport q.q) (tsupport r.q)) :
    Generated dom p Y (motion dom p (.bracket q r h)).Z := by
  obtain ⟨X,hX,hx⟩ := expand_weighted hq (level_weighted dom p q)
  obtain ⟨Z,hZ,hz⟩ := expand_weighted hr (level_weighted dom p r)
  have hg := generated_pair hX hZ hx hz (Extension.field_smooth (q.lift dom p).smooth)
    (Extension.field_smooth (r.lift dom p).smooth)
  apply (ApproximatesOn.smul hg (-1)).congr
  intro x hs
  rw [(motion dom p (.bracket q r h)).agree x hs.2,stream,field_neg,neg_one_smul,
    Pi.neg_apply,Pi.neg_apply,poisson_field ((q.lift dom p).smooth.contDiffAt.of_le (by simp))
      ((r.lift dom p).smooth.contDiffAt.of_le (by simp))]
  rfl

theorem permitted_move (hY : ProfileLift p Y) (k : Probe I)
    (hk : Probe.permitted p (traces dom p Y) k)
    (hc : IsCompact C) (hi : C ⊆ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ x ∈ C, ∀ b, |b| ≤ |t| → (motion dom p k).Φ b x ∉ inlet c) :
    Move dom p Y C ((motion dom p k).Φ t) := by
  cases k with
  | single q =>
    exact positive_move (g := motion dom p (.single q)) hY (level_cone p q).1
      (level_cone p q).2 (level_weighted dom p q) ht
      (fun x hx => (motion dom p (.single q)).agree x hx) hc hi hs
  | bracket q r h =>
    have hg := level_pair (q := q) (r := r) (dom := dom) (p := p) (Y := Y) hk.1.1 hk.2.1 h
    refine hg.move (q := motion dom p (.bracket q r h)) hY hc hi ht ?_
    intro x hx b hb
    exact hs x hx b (by rw [abs_of_nonneg hb.1,abs_of_nonneg ht]; exact hb.2)

end SingleControl.Signed
