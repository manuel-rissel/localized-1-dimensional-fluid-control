module
public import SingleControl.PassiveTracePhysicalGreen
public import SingleControl.AppendixWallBalance
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Abel

/-! # Full-wall Green identity by a smooth partition in two arclength charts -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}


open Planar.WallData (read)
open SingleControl.Calibration (Wall wallLoad)

theorem partition (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hg : ContDiff ℝ ∞ φ) :
    ∃ u v : Plane → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      EqOn u 0 (complement f 0) ∧ EqOn v 0 (complement f (L/2)) ∧ φ = u + (1:ℝ) • v := by
  obtain ⟨χ,hχ,_,ha,hb⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (compact_complement f 0).isClosed (compact_complement f (L/2)).isClosed (distinct tube dom)
  refine ⟨χ*φ,φ-χ*φ,hχ.mul hg,hg.sub (hχ.mul hg),?_,?_,?_⟩
  · intro x hx
    rw [Pi.mul_apply,(ha x).mp hx,zero_mul]
    rfl
  · intro x hx
    rw [Pi.sub_apply,Pi.mul_apply,(hb x).mp hx,one_mul,sub_self]
    rfl
  · rw [one_smul]
    abel

theorem sample_wall (f : Frame L) (hφ : Continuous φ) :
    ∃ a : Wall L, ⇑a =ᵐ[volume.restrict (Ico (0:ℝ) L)] φ ∘ f.point := by
  have hm := (hφ.comp f.cp).continuousOn.memLp_of_subset_isCompact
    (μ := (volume : Measure ℝ)) (p := 2) (isCompact_Icc (a := (0:ℝ)) (b := L))
    measurableSet_Ico Ico_subset_Icc_self
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

theorem full_pair (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hg : ContDiff ℝ ∞ φ) {p : Wall L}
    (hp : ⇑p =ᵐ[volume.restrict (Ico (0:ℝ) L)] φ ∘ f.point)
    (w : X (interior A)) :
    wallLoad tube dom p (curl (interior A) w) =
      ⟪val (interior A) w,turnField (interior A) (read dom (smooth_gradient hg).continuous)⟫_ℝ
        + ⟪curl (interior A) w, read dom hg.continuous⟫_ℝ := by
  obtain ⟨u,v,hu,hv,ha,hb,rfl⟩ := partition tube dom hg
  obtain ⟨a,he⟩ := sample_wall f hu.continuous
  obtain ⟨b,hf⟩ := sample_wall f hv.continuous
  have h : p = a+b := by
    apply Lp.ext
    rw [one_smul] at hp
    exact hp.trans ((he.add hf).symm.trans (Lp.coeFn_add a b).symm)
  obtain ⟨hr,hs⟩ := AppendixWall.read_sum dom hu hv 1
  rw [h,map_add,add_apply,band_pair tube dom hu ha he,
    band_pair tube dom hv hb hf,hr,hs,one_smul,one_smul,map_add,
    inner_add_right,inner_add_right]
  abel

end SingleControl.PassiveTrace
