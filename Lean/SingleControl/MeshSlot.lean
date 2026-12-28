module
public import SingleControl.MeshWindow
public import SingleControl.ConeHeatPrefix
import Mathlib.Tactic.Linarith

/-! # Data on a single interval of the mesh -/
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

open SingleControl.Cone.Passive

structure Slot (p : Densities c) (φ : ℝ → ℝ) (I : Set ℝ)
    (A : L → ℝ → ℝ) (G D : C(L,Signals c T)) : Prop where
  bg : Cone.Background T T I A
  trace : ∀ y, JointTrace c φ (A y) (G y)
  cone : ∀ y, ∀ᵐ t ∂time T, D y t ∈ (Cone.Inlet.directions p φ).carrier
  off : ∀ y, ∀ᵐ t ∂time T, t ∉ I → D y t = 0

theorem Slot.restrict (h : Slot p φ I A G D) (ha : 0 ≤ a) (hb : a+d ≤ T)
    (hi : a ∉ I) (hj : a+d ∉ I) :
    ∃ J B, ∃ G' D' : C(L,Signals c d), Slot p φ J B G' D' ∧
      (∀ y, EqOn (B y) (fun t => A y (a+t)) (Icc 0 d)) ∧
      ∀ y, ⇑((G'+D') y) =ᵐ[time d] fun t => (G+D) y (a+t) := by
  have hc := crop_background h.bg hi hj ha
  have hs : I ∩ Icc a (a+d) ⊆ Ioo a (a+d) := by
    rintro t ⟨hm,hl,hr⟩
    exact ⟨hl.lt_of_ne (fun e => hi (e.symm ▸ hm)),hr.lt_of_ne (fun e => hj (e ▸ hm))⟩
  have hu := advance_background hc hs
  have hm (t) (ht : t ∈ Icc 0 d) : a+t ∈ Icc a (a+d) :=
    ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩
  have he (y) : EqOn (advance a (crop a (a+d) A y)) (fun t => A y (a+t)) (Icc 0 d) :=
    fun t ht => indicator_of_mem (hm t ht) _
  obtain ⟨R,hR⟩ := shift_map (BoundaryData c) ha hb
  refine ⟨_,_,R.comp G,R.comp D,⟨hu,?_,?_,?_⟩,he,
    fun y => shift_add ha hb (hR (G y)) (hR (D y))⟩
  · intro y
    filter_upwards [shift_ae ha hb (h.trace y),hR (G y),
      ae_restrict_mem measurableSet_Icc] with t ht ht' ht''
    rw [ContinuousMap.comp_apply,ht',he y ht'']
    exact ht
  · intro y
    filter_upwards [shift_ae ha hb (h.cone y),hR (D y)] with t ht ht'
    rwa [ContinuousMap.comp_apply,ht']
  intro y
  filter_upwards [shift_ae ha hb (h.off y),hR (D y),
    ae_restrict_mem measurableSet_Icc] with t ht ht' ht'' hmiss
  rw [ContinuousMap.comp_apply,ht']
  exact ht fun hn => hmiss ⟨a+t,⟨hn,hm t ht''⟩,by simp⟩

end SingleControl.Mesh
