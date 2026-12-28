module
public import SingleControl.MeshAugment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Testing interval endpoints on a physical solution -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {X : C(K,Solenoidal Ω)} {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

theorem translate_run {U : ℝ → H Ω}
    (h : Run dom c Y φ 0 (b-a) (fun t => f (a+t)) (fun t => α (a+t)) U) :
    Run dom c Y φ a b f α (fun t => U (t-a)) := by
  intro s D hs hd he
  obtain ⟨M,l,v,g,r,hv,hg,hu⟩ := h (s-a) D (sub_nonneg.mpr hs) hd (by linarith)
  have h₁ (t : ℝ) : a+(s-a+t) = s+t := by ring
  have h₂ (t : ℝ) : s+t-a = s-a+t := by ring
  exact ⟨M,l,v,g,r,by simpa only [h₁] using hv,by simpa only [h₁] using hg,
    by simpa only [h₁,h₂] using hu⟩

theorem active_run (dom : Domain Ω Γ) (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hc : Continuous α)
    (x : Solenoidal Ω) (f : Drive Ω T) :
    ∃ U, Run dom c Y φ a b f α U ∧ U a = x.val := by
  have hd := sub_pos.mpr hab
  obtain ⟨R,hR⟩ := restrict_drive Ω ha hd.le (show a+(b-a) ≤ T by linarith)
  have hu : Continuous (fun t => α (a+t)) := hc.comp (continuous_const.add continuous_id)
  obtain ⟨M,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨g,hg⟩ := joint_trace hφ hu (b-a)
  obtain ⟨N,hN,hn⟩ := hY.velocity dom hu (b-a)
  obtain ⟨v,U,hU⟩ := solve dom zero_lt_one hd l x.property hn hN (R f) (wallSignal_trace dom g)
  refine ⟨_,translate_run (run_of_solution dom hY hu (hR f) hg (x := x) hU),?_⟩
  rw [sub_self]
  obtain ⟨_,_,_,_,hw⟩ := hU.2
  exact Path.initial hw

theorem acts_equal (hY : ProfileLift p Y) (hφ : Inlet.Trace c φ)
    (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T) (hc : Continuous α)
    (h : Acts dom c Y φ a b f α x q) (h' : Acts dom c Y φ a b f α x z) : q = z := by
  obtain ⟨U,hu,hx⟩ := active_run dom hY hφ ha hab ht hc x f
  exact (reconstruction dom.curl_bijective).injective
    (val_injective dom.isOpen ((h U hu hx).symm.trans (h' U hu hx)))

open SingleControl.Cone.Passive

theorem Supported.response [CompactSpace K] [CompactSpace L]
    (h : Supported a b B) (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ T)
    (X : C(K,Solenoidal Ω)) (F : C(K,Drive Ω T)) :
    ∃ Z : C(K × L,Scalar Ω), ∀ k y, Acts dom c Y φ a b (F k) (B y) (X k) (Z (k,y)) := by
  obtain ⟨J,hB,hJ⟩ := h
  obtain ⟨f,hf⟩ := joint_drive ha (sub_nonneg.mpr hab.le) (show a+(b-a) ≤ T by linarith) F
  have h₁ : Cone.Background (a+(b-a)) (a+(b-a)) J B := by rwa [add_sub_cancel]
  have h₂ := advance_background h₁ (a := a) (d := b-a) (by rwa [add_sub_cancel])
  obtain ⟨G,hG,Z,hZ⟩ := coupled_response dom hY hφ (sub_pos.mpr hab) h₂ X f
  refine ⟨Z,?_⟩
  intro k y
  have h := (hZ k y).acts (β := B y) hY (h₂.valid y).smooth.continuous
    (sub_pos.mpr hab) (hG y) (hf k) (fun _ => rfl)
  rwa [add_sub_cancel] at h

end SingleControl.Mesh
