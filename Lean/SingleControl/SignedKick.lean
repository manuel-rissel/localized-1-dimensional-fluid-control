module
public import SingleControl.SignedBoundary
public import SingleControl.MeshTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realizing a word and its terminal passage in a single time window -/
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


open SingleControl.Wall
variable {w e L : ℝ} {m : Cut.OutwardLift p Y}

/-- A zero-integral prefix changes the pullback and preserves the terminal
impulse and its primitive budget. A short free initial interval allows a
window starting at time zero. -/
theorem Links.kick (h : Links dom c Y φ l v)
    (hk : Mesh.Kick dom c Y φ (l.operator dom.isOpen) w e) :
    Mesh.Kick dom c Y φ (v.operator dom.isOpen) w e := by
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  have hd' : 0 < d/3 := by positivity
  have hη' : 0 < η/3 := by positivity
  have he' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hfree⟩ := short_free dom ha hd'
    (by linarith only [hd,ht] : a+d/3 ≤ T) he' X F
  have har := add_pos_of_nonneg_of_pos ha hr.1
  obtain ⟨V,hV⟩ := shifted_continuous dom zero_lt_one hr.1 ha (le_refl 0)
    (by linarith only [hd,hr.2,ht] : a+(0+r) ≤ T)
  let P : C(K,Scalar Ω) := ⟨fun k => V (recover dom (X k), F k),
    V.continuous.comp (((recover dom).continuous.comp X.continuous).prodMk F.continuous)⟩
  have hg (k : K) : Gap 1 r (fun b => F k (a+b)) (recover dom (X k)) (P k) := by
    have hp := hV (recover dom (X k),F k)
    simp only [zero_add] at hp
    exact hp
  obtain ⟨s,hs,α,hα,U,hU⟩ := h T (a+r) (d/3) (η/3) (ε/3) har hd'
    (by linarith only [hd,hr.2,ht]) hη' he' K P F
  have has := add_pos_of_pos_of_nonneg har hs.1
  obtain ⟨t,ht',β,hβ,Z,hZ⟩ := hk has.le hd'
    (by linarith only [hr.2,hs.2,ht] : a+r+s+d/3 ≤ T) hη' he' U F
  have h₁ : a ≤ a+r := le_add_of_nonneg_right hr.1.le
  have h₂ : a+r ≤ a+r+s := le_add_of_nonneg_right hs.1
  have h₃ : a+r+s ≤ a+r+s+t := le_add_of_nonneg_right ht'.1.le
  have h₀ := Piece.of_admissible ((silent Unit hη' a (a+r)).valid ())
  have hα' := Piece.of_admissible hα
  have h1 := h₀.add hα' ha h₁ h₂
  have h2 := h1.add hβ ha (h₁.trans h₂) h₃
  rw [show (0:ℝ)+0+w=w by ring, show η/3+η/3+(e+η/3)=e+η by ring] at h2
  refine ⟨r+s+t,⟨by linarith only [hr.1,hs.1,ht'.1],
    by linarith only [hr.2,hs.2,ht'.2]⟩,0+α+β,by rw [← add_assoc,← add_assoc]; exact h2,Z,?_⟩
  intro k
  have hrun := (free_acts dom c Y φ (F := F k) hr.1 (hg k)).join h₀ hα' h₁ h₂ (hU k).1
  refine ⟨by rw [← add_assoc,← add_assoc]; exact hrun.join h1 hβ (h₁.trans h₂) h₃ (hZ k).1,?_⟩
  have hclose : ‖v.operator dom.isOpen (P k) - v.operator dom.isOpen (X k)‖ < ε/3 := by
    rw [← map_sub]
    exact (v.norm_act dom.isOpen _).trans_lt (hfree k _ (hg k))
  have hleft := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (hZ k).2 (hU k).2)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hleft hclose).trans_eq (by linarith only))

theorem last_kick (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L) :
    Mesh.Kick dom c Y p.u ((Cut.last m.flow dom.isOpen L hL.le).operator dom.isOpen) (-L) L := by
  have hφ := Inlet.inlet_trace p
  have hC : ConeRealization dom p Y p.u := by
    intro T η ε
    exact Cone.Passive.realization dom hY hφ (nonzero p)
  intro a d T η ε ha hd ht hη he K _ _ _ X F
  exact physical_last hcut hC hY hφ hL ha hd ht hη he X F

theorem kick (hY : ProfileLift p Y) (hl : LocalTraces dom c Y p.u) (hp : Patch dom p Y E)
    (hcut : Cut.realizes m dom) (hL : 0 < L) {b : Plane → Plane}
    (hb : Moves (SingleControl.Chart.sources Ω E) (inlet c)ᶜ
      (Cut.initial m.flow (closure Ω) L) b) :
    Mesh.Kick dom c Y p.u ((Cut.cutWord m.flow dom (inlet_closed c).isOpen_compl
      (patch_disjoint hp) hL.le hb).operator dom.isOpen) (-L) L := by
  have hw := weighted_control dom hY (Inlet.inlet_trace p) (nonzero p)
  intro a d T η ε
  exact Links.kick (words hw hl hp m L hL b hb) (last_kick hY hcut hL)

end SingleControl.Signed
