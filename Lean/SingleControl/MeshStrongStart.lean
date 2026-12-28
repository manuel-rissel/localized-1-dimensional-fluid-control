module
public import SingleControl.MeshAfterZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive-time starts with a strong state for rough velocity data -/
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
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

theorem LocalPath.strong_start
    (h : LocalPath dom Y 0 b x f α g U)
    (hY : ProfileLift p Y) (hc : Continuous α) (hd : 0 < d) (hdb : d ≤ b) :
    ∃ s ∈ Ioo 0 d, ∃ z, LocalPath dom Y s b (recover dom z) f α g U := by
  have ha : ∀ᵐ t ∂time (b-0), ∃ v : X Ω, U t = val Ω v := by
    obtain ⟨_,_,_,_,_,_,v,hv⟩ := h
    obtain ⟨_,_,_,_,hw⟩ := hv.2
    filter_upwards [Path.agrees hw] with t ht
    exact ⟨v t,by simpa only [zero_add] using ht⟩
  have : (ae (volume.restrict (Ioo 0 d))).NeBot := by
    rw [ae_neBot,Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hd)
  have hi : Ioo 0 d ⊆ Icc 0 (b-0) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by simpa using hdb))
  obtain ⟨s,hs,v,hv⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hi ha)).exists
  refine ⟨s,hs,Spatial.curl Ω v,h.after_zero hY hc hs.1.le ?_⟩
  change U s = val Ω (reconstruction dom.curl_bijective (Spatial.curl Ω v))
  rwa [reconstruction_curl]

end SingleControl.Mesh
