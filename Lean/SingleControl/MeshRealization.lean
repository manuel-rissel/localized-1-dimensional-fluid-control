module
public import SingleControl.MeshList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Realization on every finite mesh with exact terminal primitive -/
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

open SingleControl.Pulse (primitive)

theorem Budget.full (h : Budget 0 T A B w e) (hT : 0 < T)
    (hA : Cone.Background T T I A) :
    (∃ J, Cone.Background T T J B) ∧
    (∀ y, primitive (B y) T = primitive (A y) T + w) ∧
    ∀ y t, |primitive (B y) t - primitive (A y) t| ≤ e := by
  have hi := hA.inner
  rw [sub_self] at hi
  have hu : Supported 0 T B := h.program
  have hv : Supported 0 T A := ⟨I,hA,hi⟩
  obtain ⟨J,hB,_⟩ := h.program
  have hz (y) : primitive (A y) 0 = 0 := by simp [primitive]
  refine ⟨⟨J,hB⟩,fun y => by rw [h.total,hz,sub_zero],?_⟩
  intro y t
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      |primitive (B y) s - primitive (A y) s| ≤ e := by
    simpa only [hz,sub_zero] using h.bound y s hs
  rcases le_total t 0 with ht|ht
  · obtain ⟨_,_,hp⟩ := hu.piece y
    obtain ⟨_,_,hq⟩ := hv.piece y
    rw [hp.prior le_rfl ht,hq.prior le_rfl ht,sub_zero,abs_zero]
    exact (abs_nonneg _).trans (hb _ (left_mem_Icc.mpr hT.le))
  rcases le_total t T with ht'|ht'
  · exact hb t ⟨ht,ht'⟩
  rw [hu.later y ht',hv.later y ht']
  exact hb T (right_mem_Icc.mpr hT.le)

/-- Simultaneous fixed-mesh realization of the extra wall signal and all
prescribed impulses by a single scalar control for every parameter. -/
theorem realization (dom : Domain Ω Γ) (hY : ProfileLift p Y)
    (hφ : Inlet.Trace c φ) (hne : ∃ y, φ y ≠ 0) : Realization dom p Y φ := by
  intro T η ε hT hη hε K L _ _ _ _ _ _ X F I A hA G D hg hd ho n τ hm ht Q w e _ hk
  have h : Slot p φ I A G D := ⟨hA,hg,hd,ho⟩
  have hi : 0 ∉ I := by
    have hu := hA.inner
    rw [sub_self] at hu
    exact fun h₀ => (lt_irrefl (0:ℝ)) (hu h₀).1
  have hgrid := grid_times hT hm ht
  obtain ⟨R,hR⟩ := h.read_list dom hY le_rfl hi hgrid Q
  obtain ⟨B,hB,Z,hZ⟩ := h.physical_list dom hY hφ hne hk le_rfl hi hgrid hη hε X F
  rw [List.length_ofFn] at hB
  obtain ⟨⟨J,hJ⟩,h₁,h₂⟩ := hB.full hT hA
  refine ⟨⟨⟨fun i => R ((X i.1,F i.1),i.2),R.continuous.comp
    (((X.continuous.comp continuous_fst).prodMk
      (F.continuous.comp continuous_fst)).prodMk continuous_snd)⟩,
      fun k y => hR (X k,F k) y⟩,B,⟨J,hJ⟩,h₁,h₂,?_⟩
  rintro k y g hg' z q ⟨M,l,v,U,hU,hu⟩ hq
  have hc := (hJ.valid y).smooth.continuous
  have hr := run_of_solution dom hY hc (F := ⇑(F k)) EventuallyEq.rfl hg' (x := X k) hU
  have hu₀ : U 0 = (X k).val := by
    obtain ⟨_,_,_,_,hw⟩ := hU.2
    exact Path.initial hw
  have he : z = Z (k,y) := (reconstruction dom.curl_bijective).injective
    (val_injective dom.isOpen (hu.symm.trans ((hZ k y).1 U hr hu₀)))
  rw [he]
  exact (hZ k y).2 q hq

end SingleControl.Mesh
