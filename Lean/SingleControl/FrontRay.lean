module
public import SingleControl.FrontStrip
public import SingleControl.FrontIdentification
public import SingleControl.FlowJet
public import Boundary.ReferenceWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Depth variation along an inlet trajectory and a small transverse offset -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K : Set Plane} {m d : Plane → ℝ} (Y : Extension.Flow K m)

def arc (x : Plane) (s t σ : ℝ) := Y.Φ (σ * (P t - P s)) x

def nearby (x : Plane) (s t σ : ℝ) (v : Plane) := arc Y x s t σ + σ • v

def rate (d : Plane → ℝ) (x : Plane) (s t r : ℝ) (v : Plane) :=
  fderiv ℝ d (nearby Y x s t r v) ((P t-P s) • Y.Z (arc Y x s t r) + v)

theorem nearby_zero (x : Plane) (s t : ℝ) (v : Plane) : nearby Y x s t 0 v = x := by
  simp [nearby,arc,Y.identity]

theorem rate_zero (d : Plane → ℝ) (x : Plane) (s t : ℝ) :
    rate Y d x s t 0 0 = (P t - P s) * fderiv ℝ d x (Y.Z x) := by
  simp [rate,nearby_zero,arc,Y.identity]

theorem rate_slope (hd : ContDiff ℝ ∞ d) (x : Plane) (s t : ℝ) (v : Plane)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ r ∈ Ioo 0 σ, d (nearby Y x s t σ v) = d x + σ * rate Y d x s t r v := by
  let f := fun r => d (nearby Y x s t r v)
  let g := fun r => rate Y d x s t r v
  have hg (r) : HasDerivAt f (g r) r := by
    have hr := ((Y.curve x _).scomp r ((hasDerivAt_id' r).mul_const (P t - P s))).add
      ((hasDerivAt_id' r).smul_const v)
    simp only [one_mul,one_smul] at hr
    exact (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hr
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g hσ
    (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => hg r)
  refine ⟨r,hr,?_⟩
  change _ = _ + σ * g r
  rw [he,sub_zero,mul_div_cancel₀ _ hσ.ne']
  simp [f,nearby_zero]

variable {E : Type} [TopologicalSpace E] {x v : E → Plane} {s t r : E → ℝ}

theorem arc_cont (hx : Continuous x) (hs : Continuous s) (ht : Continuous t) (hr : Continuous r) :
    Continuous (fun u => arc Y (x u) (s u) (t u) (r u)) :=
  Y.joint.continuous.comp ((hr.mul ((P_continuous.comp ht).sub (P_continuous.comp hs))).prodMk hx)

theorem nearby_cont (hx : Continuous x) (hs : Continuous s) (ht : Continuous t) (hr : Continuous r)
    (hv : Continuous v) : Continuous (fun u => nearby Y (x u) (s u) (t u) (r u) (v u)) :=
  (arc_cont Y hx hs ht hr).add (hr.smul hv)

theorem rate_cont (hd : ContDiff ℝ ∞ d) (hx : Continuous x) (hs : Continuous s)
    (ht : Continuous t) (hr : Continuous r) (hv : Continuous v) :
    Continuous (fun u => rate Y d (x u) (s u) (t u) (r u) (v u)) :=
  ((hd.continuous_fderiv (by simp)).comp (nearby_cont Y hx hs ht hr hv)).clm_apply
    ((((P_continuous.comp ht).sub (P_continuous.comp hs)).smul
      (Y.smooth.continuous.comp (arc_cont Y hx hs ht hr))).add hv)

abbrev Slot := (ℝ × ℝ × Plane) × Plane × ℝ × ℝ

theorem slot_radius {Ω Γ : Set Plane} (dom : Domain Ω Γ) {U : Set Slot} (ho : IsOpen U)
    (hw : ∀ x ∈ closure Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (0,x,s,t) ∈ U) :
    ∃ θ > 0, ∀ σ ∈ Ioo 0 θ, ∀ r ∈ Ioo 0 σ, ∀ v : Plane, ‖v‖ < θ →
      ∀ x ∈ Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ((σ,r,v),x,s,t) ∈ U := by
  have hsub : {(0:ℝ × ℝ × Plane)} ×ˢ
      (closure Ω ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ⊆ U := by
    rintro ⟨_,x,s,t⟩ ⟨rfl,hx,hs,ht⟩
    exact hw x hx s hs t ht
  obtain ⟨B,D,hB,_,hb,hD,hc⟩ := generalized_tube_lemma isCompact_singleton
    (dom.bounded.isCompact_closure.prod (isCompact_Icc.prod isCompact_Icc)) ho hsub
  obtain ⟨θ,hθ,hθ'⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hb (mem_singleton _)))
  refine ⟨θ,hθ,?_⟩
  intro σ hσ r hr v hv x hx s hs t ht
  apply hc
  refine ⟨hθ' ?_,hD ⟨subset_closure hx,hs,ht⟩⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hr.1,abs_of_pos hσ.1]
  exact max_lt hσ.2 (max_lt (hr.2.trans hσ.2) hv)

end SingleControl.Reversal
