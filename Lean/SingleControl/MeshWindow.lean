module
public import SingleControl.MeshTarget
public import SingleControl.ConeHeatRestrict
import Mathlib.Tactic.Linarith

/-! # Restriction at a pair of silent instants preserves smooth parameter families -/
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

def crop (a b : ℝ) (A : L → ℝ → ℝ) (y : L) := (Icc a b).indicator (A y)

theorem crop_local (h : Cone.Background T T I A) (ha : a ∉ I) (hb : b ∉ I) (t : ℝ) :
    ∃ U ∈ 𝓝 t, IsOpen U ∧ ∃ B : L → ℝ → ℝ, (∀ y, EqOn (crop a b A y) (B y) U) ∧
      (∀ y, ContDiff ℝ ∞ (B y)) ∧
      ∀ n, Continuous (fun i : L × ℝ => iteratedDeriv n (B i.1) i.2) := by
  by_cases ht : t ∈ Ioo a b
  · refine ⟨_,isOpen_Ioo.mem_nhds ht,isOpen_Ioo,A,?_,fun y => (h.valid y).smooth,h.joint⟩
    exact fun y _ hu => indicator_of_mem (Ioo_subset_Icc_self hu) _
  have hu := (h.compact.isClosed.inter (isClosed_Icc (a := a) (b := b))).isOpen_compl
  have ht' : t ∈ (I ∩ Icc a b)ᶜ := by
    rintro ⟨hi,hl,hr⟩
    exact ht ⟨hl.lt_of_ne (fun e => ha (e.symm ▸ hi)),hr.lt_of_ne (fun e => hb (e ▸ hi))⟩
  have hz := silent_background L T
  refine ⟨_,hu.mem_nhds ht',hu,_,?_,fun y => (hz.valid y).smooth,hz.joint⟩
  intro y s hs
  by_cases hs' : s ∈ Icc a b
  · unfold crop
    rw [indicator_of_mem hs']
    exact Function.notMem_support.mp fun hn => hs ⟨h.common y (subset_tsupport _ hn),hs'⟩
  exact indicator_of_notMem hs' _

theorem crop_background (h : Cone.Background T T I A) (ha : a ∉ I) (hb : b ∉ I)
    (ha' : 0 ≤ a) : Cone.Background b b (I ∩ Icc a b) (crop a b A) := by
  have hc := h.compact.inter_right (isClosed_Icc (a := a) (b := b))
  refine background ?_ hc ?_ ?_ ?_
  · intro y
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨U,hu,_,B,he,hs,_⟩ := crop_local h ha hb t
    exact (hs y).contDiffAt.congr_of_eventuallyEq ((he y).eventuallyEq_of_mem hu)
  · rintro t ⟨hi,hl,hr⟩
    exact ⟨ha'.trans_lt (hl.lt_of_ne (fun e => ha (e.symm ▸ hi))),
      hr.lt_of_ne (fun e => hb (e ▸ hi))⟩
  · intro y
    apply closure_minimal _ hc.isClosed
    intro t ht
    have ht' : t ∈ Icc a b := by_contra fun hn => ht (indicator_of_notMem hn _)
    refine ⟨h.common y (subset_tsupport _ ?_),ht'⟩
    exact fun hn => ht ((indicator_of_mem ht' (A y)).trans hn)
  intro n
  refine continuous_iff_continuousAt.mpr fun i => ?_
  obtain ⟨U,hu,ho,B,he,_,hj⟩ := crop_local h ha hb i.2
  refine (hj n).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hu] with j hj'
  exact ((he j.1).eventuallyEq_of_mem (ho.mem_nhds hj')).iteratedDeriv_eq n

end SingleControl.Mesh
