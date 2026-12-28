module
public import SingleControl.JointWallSelect

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joining positive compensation, intermediate words and the negative last cut -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


variable {u : Cut.OutwardLift m Y} {ℓ δ : ℝ}


variable {E W : Set Plane} {hu : IsOpen W} {hd : Disjoint W (frontier Ω ∩ E)}
  {v : Plane → Plane}


/-- A common physical scalar control realizes a prescribed Hamiltonian update
on a compact set. The intermediate word is tested only after the ideal cut.
The first and last normal integrals cancel exactly. -/
theorem Words.quick (h : Words dom u φ E W hu hd)
    (ho : IsOpen E) (hne : (frontier Ω ∩ E).Nonempty)
    (hi : Ω ⊆ W) (hs : ∀ L : ℝ, 0 < L → Cut.initial u.flow (closure Ω) L ⊆ W)
    (hC : ConeRealization dom m Y φ) (hcut : Cut.realizes u dom)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) (hf : Hamilton.Allowed Ω v) :
    Quick dom c Y φ (Grid.pull (hf.area dom)) := by
  intro T a d η ε ha hD ht hη he K _ _ _ X F
  have hd' : 0 < d/3 := by positivity
  have he' : 0 < ε/4 := by positivity
  have hη' : 0 < η/5 := by positivity
  obtain ⟨r,hr,ρ,hρ,hcomp⟩ := compensation dom hY hφ ha.le hd'
    (by linarith only [hD,ht] : a+d/3 ≤ T) he' X F
  obtain ⟨L,hL,hL',w,hw,hideal⟩ := select_word dom u ho hne hu hi hd hs hf
    (isCompact_range X.continuous) he' (lt_min hρ hη')
  obtain ⟨hρ',hη''⟩ := lt_min_iff.mp hL'
  obtain ⟨α,hα,Z,hZ⟩ := hcomp L ⟨hL,hρ'⟩
  have har := add_pos ha hr.1
  obtain ⟨s,hs',β,hβ,U,hU⟩ := h L hL w hw T (a+r) (d/3) (η/5) (ε/4) har hd'
    (by linarith only [hr.2,hD,ht]) hη' he' K Z F
  have hb := Piece.of_admissible hβ
  have has := add_pos_of_pos_of_nonneg har hs'.1
  obtain ⟨t,ht',γ,hγ,V,hV⟩ := physical_last hcut hC hY hφ hL has.le hd'
    (by linarith only [hr.2,hs'.2,ht] : a+r+s+d/3 ≤ T) hη' he' U F
  have h₁ : a ≤ a+r := le_add_of_nonneg_right hr.1.le
  have h₂ : a+r ≤ a+r+s := le_add_of_nonneg_right hs'.1
  have h₃ : a+r+s ≤ a+r+s+t := le_add_of_nonneg_right ht'.1.le
  have hp := hα.add hb ha.le h₁ h₂
  have hm := (hp.add hγ ha.le (h₁.trans h₂) h₃).balanced
    (by simp) (by linarith only [hη'',hη] : L+η/5+(L+η/5) < η)
  refine ⟨r+s+t,⟨add_nonneg (add_nonneg hr.1.le hs'.1) ht'.1.le,
    by linarith only [hr.2,hs'.2,ht'.2]⟩,α+β+γ,by rw [← add_assoc,← add_assoc]; exact hm,V,?_⟩
  intro k
  have hrun := (hZ k).1.join hα hb h₁ h₂ (hU k).1
  refine ⟨by rw [← add_assoc,← add_assoc]; exact hrun.join hp hγ (h₁.trans h₂) h₃ (hV k).1,?_⟩
  let R := Cut.cutWord u.flow dom hu hd hL.le hw
  have hclose : ‖R.operator dom.isOpen (Z k) - R.operator dom.isOpen (X k)‖ < ε/4 := by
    rw [← map_sub]
    exact (R.norm_act dom.isOpen _).trans_lt (hZ k).2
  have hleft := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (hV k).2 (hU k).2)
  have hright := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add hclose (hideal _ (mem_range_self k)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hleft hright).trans_eq (by linarith only))

theorem Words.elementary (h : Words dom u φ E W hu hd)
    (ho : IsOpen E) (hne : (frontier Ω ∩ E).Nonempty)
    (hi : Ω ⊆ W) (hs : ∀ L : ℝ, 0 < L → Cut.initial u.flow (closure Ω) L ⊆ W)
    (hC : ConeRealization dom m Y φ) (hcut : Cut.realizes u dom)
    (hY : ProfileLift m Y) (hφ : Inlet.Trace c φ) :
    Elementary dom c Y φ := by
  intro ψ hψ hc hψ' g t
  exact h.quick ho hne hi hs hC hcut hY hφ (Hamilton.Allowed.flow hψ hc hψ' g t)

end SingleControl.JointWall
