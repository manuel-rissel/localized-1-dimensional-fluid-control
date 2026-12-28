module
public import Planar.TwoDisk.Geometry
public import Mathlib.Analysis.Complex.Isometry

/-! # Orthogonal changes of frame on the local disk -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter Metric Planar.Interior Planar.Interior.TwoDisk
open Planar.Interior.Shifts (disk mem_disk)
open FlowAnalysis.PhysicalStress (divergence)
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open scoped ContDiff Topology ComplexConjugate
local notation "P" => ℝ × ℝ
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "Frame" => ℂ ≃ₗᵢ[ℝ] ℂ
variable {z y : P} {m n : ℂ} {b R L r κ η D : ℝ} {u A M C : P → P}


/-- Isometries are expressed in the Euclidean metric of the chart. -/
def axes (e : Frame) : P ≃L[ℝ] P :=
  (ℭ).trans (e.toContinuousLinearEquiv.trans χ)

theorem axes_apply (e : Frame) (x : P) : axes e x = χ (e (ℭ x)) := rfl

theorem axes_code (e : Frame) (x : P) : ℭ (axes e x) = e (ℭ x) :=
  (χ).symm_apply_apply _

theorem axes_center (e : Frame) (a : ℂ) : axes e (χ a) = χ (e a) := by
  rw [axes_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem axes_cancel (e : Frame) (x : P) : axes e.symm (axes e x) = x := by
  rw [axes_apply,axes_code,e.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem axes_disk (e : Frame) (hr : 0 < r) :
    axes e z ∈ disk (axes e y) r ↔ z ∈ disk y r := by
  rw [mem_disk hr,mem_disk hr,axes_code,axes_code,e.isometry.dist_eq]

theorem orthogonal_geometry (e : Frame) (h : Geometry m n b R L) :
    Geometry (e m) (e n) b R L := by
  have hback (p w : ℂ) (hp : p ∈ closedBall (e w) b) : e.symm p ∈ closedBall w b := by
    rw [mem_closedBall,← e.isometry.dist_eq,e.apply_symm_apply]
    exact hp
  obtain ⟨f,hf⟩ := h.half
  refine ⟨h.radius,h.bound,by rw [e.norm_map,e.norm_map,h.orbit],?_,
    f.comp e.symm.toLinearEquiv.toLinearMap,?_⟩
  · exact disjoint_left.mpr fun p hn hm =>
      disjoint_left.mp h.apart (hback p n hn) (hback p m hm)
  intro p hp
  have hx := hf (e.symm p) (hp.imp (hback p m) (hback p n))
  exact ⟨by simpa only [e.symm.norm_map] using hx.1,hx.2⟩

def push (e : Frame) (u : P → P) (x : P) : P := axes e (u (axes e.symm x))

theorem push_at (e : Frame) (u : P → P) (x : P) :
    push e u (axes e x) = axes e (u x) := by rw [push,axes_cancel]

theorem push_trans (e f : Frame) (u : P → P) :
    push (e.trans f) u = push f (push e u) := by
  funext x
  simp only [push,axes_apply,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_trans,ContinuousLinearEquiv.symm_apply_apply]

theorem push_add (e : Frame) (u v : P → P) :
    push e (u+v) = push e u + push e v := by
  funext x
  rw [push,Pi.add_apply,map_add]; rfl

theorem push_ne (e : Frame) (h : u ≠ 0) : push e u ≠ 0 := by
  intro he
  apply h
  funext x
  apply (axes e).injective
  rw [← push_at,he,Pi.zero_apply,Pi.zero_apply,map_zero]

theorem push_rotation (a : Circle) (u : P → P) :
    push (rotation a) u = rotate 0 (a:ℂ) u := by
  funext x
  obtain ⟨x,rfl⟩ := (axes (rotation a)).surjective x
  have eq (y : P) : axes (rotation a) y = spin a y := rfl
  rw [push_at,eq,eq,← pivot_origin (a:ℂ) x,rotate_at (Circle.norm_coe a)]

end SingleControl.PeriodicExtra
