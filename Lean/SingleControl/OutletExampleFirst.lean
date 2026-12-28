module
public import SingleControl.OutletExampleMirror

/-! # Linearized invisibility for both outlets of the disk -/

@[expose] public noncomputable section
namespace SingleControl.OutletExample
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.Invisible
open scoped Topology InnerProductSpace ContDiff Real

open EndpointRank
variable {ν a T : ℝ}

theorem disk_blocks :
    ∃ Z : Scalar Chart.disk, HarmonicExtension left spin Z ∧ HarmonicExtension moved spin Z ∧
      (∀ᵐ x ∂volume.restrict Chart.disk, Z x = -Z (diameter.act x)) ∧
      ∀ (m : DirichletModes Chart.disk) (r : ℝ),
        (∀ᵐ x ∂volume.restrict Chart.disk, block m r Z x = -block m r Z (diameter.act x)) ∧
        (∫ x in Chart.disk, block m r Z x) = 0 := by
  obtain ⟨Z,_,hZ,_⟩ := modal_law Chart.disk_domain original spin_trace one_pos one_pos
    (by norm_num : (1:ℝ) < 2)
  have hW : HarmonicExtension moved spin Z := by
    obtain ⟨u,hu,he,hi,ho⟩ := hZ
    exact ⟨u,hu,he,hi,ho⟩
  exact ⟨Z,hZ,hW,odd_extension Chart.disk_domain spin_trace left_symmetric hZ,fun m r =>
    ⟨odd_blocks Chart.disk_domain spin_trace left_symmetric hZ m r,
      symmetric_mass Chart.disk_domain spin_trace left_symmetric hZ m r⟩⟩

theorem both_silent (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    Silent Chart.disk_domain original spin ν a T ∧ Silent Chart.disk_domain shifted spin ν a T :=
  moved_outlet Chart.disk_domain Chart.disk_domain spin_trace left_symmetric shifted
    rfl (fun _ _ => rfl) hν ha hat

theorem left_undetectable (hν : 0 < ν) (ha : 0 < a) (hat : a < T) :
    ∀ u : space a T true, ¬Detects Chart.disk_domain original spin ν u :=
  symmetric_silent Chart.disk_domain spin_trace left_symmetric hν ha hat

theorem left_obstructed : ¬Steering original spin ∧ ¬FromRest Chart.disk_domain original spin := by
  have h : ¬NoReflection original spin :=
    fun hn => noReflection_iff.mp hn ⟨diameter,left_symmetric⟩
  exact ⟨fun hs => h (hs.noReflection Chart.disk_domain spin_trace),
    fun hs => h (hs.noReflection spin_trace)⟩

end SingleControl.OutletExample
