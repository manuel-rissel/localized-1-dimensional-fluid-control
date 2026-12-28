module
public import SingleControl.CalibrationFixedAngle
public import SingleControl.CalibrationAvailable
public import SingleControl.ConeFrameEffective
public import SingleControl.PulseResidualLimit
public import SingleControl.CalibrationSignedBounds
public import SingleControl.CalibrationRemainder
public import SingleControl.PulseFixedAux
public import SingleControl.MeshRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The effective equation and its common free interval -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open scoped InnerProductSpace
set_option maxHeartbeats 1500000

open SingleControl.Pulse.Cartesian.Flux
variable {Γ A : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot}
  {T K h γ β C Δ : ℝ}

variable {dom : Domain (interior A) Γ} {l : VelocityInterpolation (interior A) K}
  {G : Load (interior A) T} {B : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}
variable {D : ℝ} {q : Cut dom T Δ γ h β C p l G B}
  {v : Cone.Rough.V (interior A) T}
variable {a b t μ : ℝ} {w : Cone.Rough.V (interior A) T} {M N : Scalar (interior A) →L[ℝ] H (interior A)}

open Planar.ArcControl
variable {L δ : ℝ} {E : Set Plane} {f : Frame L} {c : Arcs (interior A) Γ}
  {y : Cone.Rough.BoundaryData c}

variable {x : H (interior A)} {s : ℝ} {r : Lp ℝ 2 (time T)} {e : Wall L} {g : Signals c T}
  {b₀ : ℝ → ℝ} {j : Lp (H (interior A)) 2 (time T)}
  {D₀ : Cone.Rough.V (interior A) T →L[ℝ] Load (interior A) T}

private theorem append_zero {E : Type} [AddCommGroup E] {x y w : E}
    (he : w = x+y) (hy : y = 0) : w = x := by rw [he,hy,add_zero]

theorem corrected_tail {Z : Load (interior A) T} (hb : b < s) (hs : 0 ≤ s)
    (h : BodyOnly s (Z + D₀ w) j)
    (hw : ∀ᵐ t ∂time T, t ∉ Ioc a b → G t = 0)
    (hv : Transported B (window a b μ M N)) :
    BodyOnly s ((Z+G)+(D₀+B) w) j := by
  have he : ∀ᵐ t ∂time T, t ∉ Ioc a b → ((Z+G)+(D₀+B) w) t = (Z + D₀ w) t := by
    filter_upwards [hw,hv w,Lp.coeFn_add Z G,Lp.coeFn_add (D₀ w) (B w),
      Lp.coeFn_add (Z+G) ((D₀+B) w),Lp.coeFn_add Z (D₀ w)] with t ht hd h₁ h₂ h₃ h₄
    intro hn
    have h₀ : B w t = 0 := by
      refine ContinuousLinearMap.ext fun z => ?_
      rw [hd z,window,indicator_of_notMem hn]
      simp
    have h₂' : (D₀ + B) w t = D₀ w t := append_zero h₂ h₀
    have h₁' : (Z+G) t = Z t := append_zero h₁ (ht hn)
    exact h₃.trans ((congrArg₂ (·+·) h₁' h₂').trans h₄.symm)
  filter_upwards [h,ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs) he] with t ht hi he
  exact (he (fun h => (hb.trans_le hi.1).not_ge h.2)).trans ht

theorem target_inactive (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (e : Wall L)
    (hr : ⇑r =ᵐ[time T] (Ioc a b).indicator b₀)
    (hg : ⇑g =ᵐ[time T] (Ioc a b).indicator (fun t => b₀ t • y)) :
    ∀ᵐ t ∂time T, t ∉ Ioc a b → (targetLoad dom g + errorLoad tube dom e r) t = 0 := by
  have he : ⇑(errorLoad tube dom e r) =ᵐ[time T] fun t => r t • ((wallLoad tube dom e).comp (curl (interior A))) :=
    scaled_eq _ _
  filter_upwards [wallMap_ae 1 (wallSignal dom c T g),wallSignal_ae dom g,
    Lp.coeFn_add (targetLoad dom g) (errorLoad tube dom e r),hg,hr,he]
    with t ht hw ha hg hr he
  intro hn
  have h₁ : targetLoad dom g t = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [targetLoad,ht z,one_mul,← dual_eval,hw,insertion_eq,hg,indicator_of_notMem hn]
    simp
  have h₂ : errorLoad tube dom e r t = 0 := by
    rw [he,hr,indicator_of_notMem hn,zero_smul]
  exact (append_zero ha h₂).trans h₁

theorem effective_path {Z : Load (interior A) T}
    (hx : x ∈ Solenoidal (interior A)) (hB : Bounded D₀ C) (hm : Transported B (window a b μ M N))
    (hz : ∀ w : Cone.Rough.V (interior A) T, BodyOnly s (Z + D₀ w) j) (hb : b < s) (hs : 0 < s) (hT : s < T)
    (hg : ∀ᵐ t ∂time T, t ∉ Ioc a b → G t = 0)
    (dom : Domain (interior A) Γ) (l : VelocityInterpolation (interior A) K) :
    ∃ w W, Path l 1 x w ((Z + G)+(D₀ + B) w) W ∧ FinalBalance l s j w W := by
  refine (exists_path dom zero_lt_one (hs.trans hT) l hx (drift_add (window_bound hm) hB)
    (Z+G)).elim ?_
  intro w hw
  refine hw.elim ?_
  intro W hW
  exact ⟨w,W,hW,path_final hW hs.le (corrected_tail hb hs.le (hz w) hg hm)⟩

theorem read_path {x : Solenoidal (interior A)} {q : Scalar (interior A)}
    {Y : H (interior A)} {α : ℝ → ℝ} {J : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    (hn : Multiplies T (fun t => α t • Y) J) (ht : Transported D₀ J)
    (h : JointWall.Reads dom Y x j α g q) (hi : JointWall.Idle s α g) (hs : 0 ≤ s)
    (l : VelocityInterpolation (interior A) K) :
    ∃ w W, Path l 1 x.val w (Cone.Rough.wallLoad dom 1 j g + D₀ w) W ∧
      FinalBalance l s j w W ∧ Mesh.vorticity (interior A) W T = q := by
  obtain ⟨_,_,w,W,hw,he⟩ := h
  have p := (JointWall.switch hw l).path hn ht
  have hm := Mesh.load_late dom hs j hn ht (hi.mono fun _ h => h.1)
    (hi.mono fun _ h => h.2) w
  exact ⟨w,W,p,path_final p hs hm,Mesh.vorticity_recovered dom he⟩

end SingleControl.Calibration
