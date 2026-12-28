module

public import Planar.InteriorProof.StreamReturn

/-! # Convection in the rigid core of a steady vortex -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
variable {A W f g : Plane → ℝ} {x z : Plane}

def J (v : Plane) : Plane := (-v.2,v.1)

def RigidAt (A : Plane → ℝ) (z x : Plane) : Prop :=
  Extension.field A =ᶠ[𝓝 x] fun y => J (y-z)

theorem RigidAt.congr (ha : RigidAt A z x) (he : W =ᶠ[𝓝 x] A) :
    RigidAt W z x := by
  refine EventuallyEq.trans ?_ ha
  filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
  simp only [Extension.field,hy]

theorem RigidAt.lap (ha : RigidAt A z x) : fderiv ℝ (Moments.lap A) x = 0 := by
  have h₁ : Moments.part (1,0) A =ᶠ[𝓝 x] fun y => y.1 - z.1 := by
    filter_upwards [ha] with y hy
    exact congrArg Prod.snd hy
  have h₂ : Moments.part (0,1) A =ᶠ[𝓝 x] fun y => y.2 - z.2 := by
    filter_upwards [ha] with y hy
    exact neg_injective (congrArg Prod.fst hy)
  have he : Moments.lap A =ᶠ[𝓝 x] fun _ => (2:ℝ) := by
    filter_upwards [h₁.fderiv (𝕜 := ℝ), h₂.fderiv (𝕜 := ℝ)] with y he₁ he₂
    change fderiv ℝ (Moments.part (1,0) A) y (1,0) +
      fderiv ℝ (Moments.part (0,1) A) y (0,1) = 2
    rw [he₁,he₂,((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub_const z.1).fderiv,
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).sub_const z.2).fderiv]
    norm_num
  rw [he.fderiv_eq,fderiv_const_apply]

theorem field_plus (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Plane) :
    Extension.field (f+g) x = Extension.field f x + Extension.field g x := by
  simp only [Extension.field, fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x),add_apply,neg_add,Prod.mk_add_mk]

theorem steady_plus (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : Moments.selfCurl f = 0) (ht : Moments.selfCurl g = 0)
    (hd : Disjoint (tsupport f) (tsupport g)) : Moments.selfCurl (f+g) = 0 := by
  funext x
  have he := Moments.self_polarization hf hg x
  rwa [hs,ht,bracket_disjoint hd,Pi.zero_apply,sub_zero,sub_zero] at he

theorem steady_neg (hf : ContDiff ℝ ∞ f) (hs : Moments.selfCurl f = 0) :
    Moments.selfCurl (-f) = 0 := by
  have h : Moments.selfCurl (0 : Plane → ℝ) = 0 := by
    funext x
    simp [Moments.selfCurl,Extension.field]
    exact map_zero _
  have he := steady_diff (f := 0) contDiff_const hf h hs (by simp)
  rwa [zero_sub] at he

theorem lap_neg (hf : ContDiff ℝ ∞ f) : planarLap (-f) = -planarLap f := by
  have h : planarLap (0 : Plane → ℝ) = 0 := by funext x; simp [planarLap]
  have he := lap_minus (f := 0) contDiff_const hf
  rwa [h,zero_sub,zero_sub] at he

/-- Convection of a steady stream in the rigid zone of another steady
stream reduces to the angular derivative of the moving curl. -/
theorem rigid_convection (ha : ContDiff ℝ ∞ A) (hw : ContDiff ℝ ∞ W)
    (h₁ : Moments.selfCurl A = 0) (h₂ : Moments.selfCurl W = 0)
    (hr : ∀ y ∈ tsupport W, RigidAt A z y) (x : Plane) :
    Moments.selfCurl (A+W) x = fderiv ℝ (planarLap W) x (J (x-z)) := by
  have hz : fderiv ℝ (Moments.lap A) x (Extension.field A x) = 0 := congrFun h₁ x
  have hv : fderiv ℝ (Moments.lap W) x (Extension.field W x) = 0 := congrFun h₂ x
  rw [Moments.selfCurl,Shifts.lap_eq _ hw,Moments.lap_add ha hw,field_plus ha hw,
    fderiv_add ((Moments.lap_smooth ha).differentiable (by simp) x)
      ((Moments.lap_smooth hw).differentiable (by simp) x),add_apply,map_add,map_add,hz,hv]
  by_cases h : x ∈ tsupport W
  · have he : Extension.field A x = J (x-z) := (hr x h).eq_of_nhds
    rw [(hr x h).lap,he]
    simp
  · have he := fderiv_of_notMem_tsupport ℝ (f := planarLap W) (x := x)
      (fun ht => h (planarLap_support _ ht))
    rw [Shifts.lap_eq W hw] at he
    simp [field_off h,he]

end Planar.Interior.Passage
