module
public import SingleControl.JointWallWeak

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reading a strong endpoint after a common positive free interval -/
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


/-- Both terms of the variational wall equation vanish on the tail. -/
def Idle (b : ℝ) (α : ℝ → ℝ) (g : Signals c d) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc b d), α t = 0 ∧ g t = 0

theorem idle_trace (hb : 0 ≤ b) (h : JointTrace c φ α g) (ha : ∀ t, b ≤ t → α t = 0) :
    Idle b α g := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb) h,
    ae_restrict_mem measurableSet_Icc] with t ht hi
  refine ⟨ha _ hi.1,Lp.ext ?_⟩
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 (Cone.Inlet.ds c)] with y hy hy'
  rw [hy,hy',ha _ hi.1,zero_mul,Pi.zero_apply]

theorem tangent {x : H Ω} {v : V Ω d} (h : Solution l 1 x (fun t => α t • Y)
    f (wallSignal dom c d g) v U) (ht : t ∈ Icc 0 d) : U t ∈ Solenoidal Ω := by
  obtain ⟨_,_,_,_,hw⟩ := h.2
  exact Cone.Rough.Path.tangent hw t ht

theorem read_tail {x₀ : H Ω} {v : V Ω d}
    (h : Solution l 1 x₀ (fun t => α t • Y) f (wallSignal dom c d g) v U)
    (hb : 0 ≤ b) (hbd : b < d) (hi : Idle b α g)
    (he : U b = x.val) (hq : Gap 1 (d-b) (fun t => f (b+t)) x q) :
    U d = (recover dom q).val := by
  have h₀ : ∀ᵐ t ∂volume.restrict (Icc b d), α t • Y = 0 := by
    filter_upwards [hi] with t ht
    rw [ht.1,zero_smul]
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc b d), wallSignal dom c d g t = 0 := by
    filter_upwards [hi,ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hb)
      (wallSignal_ae dom g)] with t ht hw
    exact hw.trans (by rw [ht.2,map_zero])
  have hv := (h.smoothing dom zero_lt_one hb hbd.le le_rfl h₀ h₁).1 d
    (right_mem_Ioc.mpr hbd)
  have hr := h.restart hb hbd.le le_rfl h₀ h₁
  rw [he] at hr
  obtain ⟨r,hr,_⟩ := hr
  have hz : Gap 1 (d-b) (fun t => f (b+t)) x (curl Ω (strongValue Ω (U d))) :=
    ⟨r,_,by simp only [hr,add_sub_cancel]; exact hv,rfl⟩
  have hf := Planar.Interior.Passage.shift_force hb hbd.le le_rfl (Lp.memLp f)
  rw [hq.unique hz dom zero_lt_one (sub_pos.mpr hbd) hf]
  change U d = val Ω (reconstruction dom.curl_bijective _)
  rw [reconstruction_curl]
  exact hv.symm

end SingleControl.JointWall
