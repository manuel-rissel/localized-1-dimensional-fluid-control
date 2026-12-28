module
public import SingleControl.PulseBackgroundJet
public import SingleControl.ConeFrameNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Registration of a tubular frame with a full arclength circuit -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.ExtensionBounds
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Wall Extension)
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough (frame_normal)
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {L δ : ℝ} {f : Frame L}

theorem wall_point (tube : Tube f A E δ) (s : ℝ) : f.point s ∈ frontier (interior A) := by
  rw [tube.wall_interior,tube.wall]
  exact mem_range_self _

theorem same_path (tube : Tube f A E δ) (w : WallMotion dom) :
    f.point = w.path (f.point 0) := by
  obtain ⟨R,hR⟩ := dom.bounded.closure.subset_closedBall (0 : Plane)
  obtain ⟨K,hK⟩ := w.flow.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) R) (isCompact_closedBall _ _)
  have hd (t : ℝ) : HasDerivAt f.point (w.flow.Z (f.point t)) t := by
    refine (f.dpoint t).congr_deriv ?_
    apply vectorEquiv.injective
    simp only [vectorEquiv_apply,w.vector_field (wall_point tube _),← frame_normal tube w]
    ext i
    fin_cases i <;> simp [rotate,vector]
  funext t
  have h₀ : (0 : ℝ) ∈ Ioo (-|t|-1) (|t|+1) := by
    constructor <;> linarith [abs_nonneg t]
  have hh := ODE_solution_unique_of_mem_Icc
    (v := fun _ => w.flow.Z) (s := fun _ => Metric.closedBall 0 R)
    (fun _ _ => hK) h₀ f.cp.continuousOn (fun x _ => hd x)
    (fun x _ => hR (wall_point tube x).1) (w.path_smooth _).continuous.continuousOn
    (fun x _ => w.curve _ x) (fun x _ => hR (w.on_wall (wall_point tube 0) x).1)
    (w.path_zero _).symm
  exact hh (show t ∈ Icc (-|t|-1) (|t|+1) by
    constructor <;> linarith [neg_abs_le t,le_abs_self t])

theorem frame_inj (tube : Tube f A E δ) (w : WallMotion dom) :
    InjOn f.point (Ico 0 L) := by
  intro x hx y hy he
  have hn : f.n x = f.n y := by
    apply vectorEquiv.injective
    rw [vectorEquiv_apply,vectorEquiv_apply,frame_normal tube w,frame_normal tube w,he]
  have hδ : δ/2 ∈ Ioo 0 δ := ⟨half_pos tube.depth,half_lt_self tube.depth⟩
  have h : f.map (x,δ/2) = f.map (y,δ/2) := by
    simp only [Frame.map,Frame.chart,he,hn]
  exact congrArg Prod.fst (tube.injective (show (x,δ/2) ∈ Pulse.Cartesian.strip L δ
    from ⟨hx,hδ⟩) ⟨hy,hδ⟩ h)

theorem registered (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    ∃ c : Wall dom, c.L = L ∧ c.path = f.point := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  have he := same_path tube w
  have hb : w.path (f.point 0) L = f.point 0 := by
    rw [← he]
    simpa using f.period 0
  have hm (t) (ht : 0 < t) (hr : w.path (f.point 0) t = f.point 0) : L ≤ t := by
    rw [← he] at hr
    exact le_of_not_gt fun h =>
      ht.ne ((frame_inj tube w ⟨ht.le,h⟩ ⟨le_rfl,f.length⟩ hr).symm)
  exact ⟨⟨w,f.point 0,wall_point tube 0,L,f.length,hb,hm⟩,rfl,he.symm⟩

end SingleControl.ImpulseGeneral.ExtensionBounds
