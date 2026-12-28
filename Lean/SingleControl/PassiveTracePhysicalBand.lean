module
public import SingleControl.PassiveTracePhysicalArcs
public import SingleControl.ConeWallData
public import SingleControl.ConeFramePeriod
import Mathlib.Tactic.Linarith

/-! # Reading the wall values in a single chart -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}


def bandValue (f : Frame L) (θ : ℝ) (φ : Plane → ℝ) :=
  (Ioo (0:ℝ) (3*L/4)).indicator (fun x => φ (f.point (θ+x)))

theorem band_off (f : Frame L) (θ : ℝ) (φ : Plane → ℝ) (x : ℝ)
    (hx : x ∉ Ioo (0:ℝ) (3*L/4)) : bandValue f θ φ x = 0 :=
  indicator_of_notMem hx _

theorem band_eq (hφ : EqOn φ 0 (complement f θ)) {x : ℝ} (hx : x ∈ Ico 0 L) :
    bandValue f θ φ x = φ (f.point (θ+x)) := by
  by_cases hi : x ∈ Ioo (0:ℝ) (3*L/4)
  · exact indicator_of_mem hi _
  rw [band_off f θ φ x hi]
  by_cases he : 0 = x
  · rw [← he,add_zero,← f.period θ]
    exact (hφ ⟨L,⟨by linarith [f.length],le_rfl⟩,rfl⟩).symm
  exact (hφ ⟨x,⟨not_lt.mp (fun h => hi ⟨lt_of_le_of_ne hx.1 he,h⟩),hx.2.le⟩,rfl⟩).symm

theorem band_periodic (hφ : EqOn φ 0 (complement f θ)) :
    fullTrace f θ (bandValue f θ φ) = φ ∘ f.point := by
  funext t
  rw [fullTrace,band_eq hφ (toIcoMod_mem_Ico' f.length (t-θ)),point_translate]
  rfl

theorem band_on_wall (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hφ : EqOn φ 0 (complement f θ)) :
    OnWall (arcs tube dom θ) φ := by
  intro x hx hn
  rw [tube.wall_interior,tube.wall] at hx
  obtain ⟨t,rfl⟩ := hx
  change (φ ∘ f.point) t = 0
  rw [← band_periodic hφ]
  apply band_off
  intro ht
  exact hn ⟨_,Or.inl ht,point_translate f θ t⟩

theorem band_signal (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hc : Continuous φ) (hφ : EqOn φ 0 (complement f θ)) :
    ∃ q : Cone.Rough.BoundaryData (arcs tube dom θ),
      ⇑q =ᵐ[Cone.Inlet.ds (arcs tube dom θ)] φ ∘ (arcs tube dom θ).ξ ∧
      ⇑q =ᵐ[Cone.Inlet.ds (arcs tube dom θ)] bandValue f θ φ := by
  let c := arcs tube dom θ
  have hsub : Planar.ArcControl.region c ⊆ Ico 0 L := by
    change Ioo 0 (3*L/4) ∪ Ioo (7*L/8) (15*L/16) ⊆ Ico 0 L
    rintro x (⟨h,h'⟩|⟨h,h'⟩) <;> constructor <;> linarith [f.length]
  have hm : MemLp (φ ∘ c.ξ) 2 (Cone.Inlet.ds c) :=
    ((hc.comp c.smooth.continuous).continuousOn.memLp_of_subset_isCompact
      (isCompact_Icc (a := (0:ℝ)) (b := L))
      (show MeasurableSet (Planar.ArcControl.region c) from measurableSet_Ioo.union measurableSet_Ioo)
      (hsub.trans Ico_subset_Icc_self))
  refine ⟨hm.toLp _,hm.coeFn_toLp,hm.coeFn_toLp.trans ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (show MeasurableSet (Planar.ArcControl.region c) from measurableSet_Ioo.union measurableSet_Ioo)]
    with x hx
  exact (band_eq hφ (hsub hx)).symm

end SingleControl.PassiveTrace
