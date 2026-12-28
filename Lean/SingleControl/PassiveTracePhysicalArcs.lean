module
public import SingleControl.PassiveTracePhysicalFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two overlapping inlet charts cover the full wall -/

@[expose] public noncomputable section
namespace SingleControl.PassiveTrace

open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open SingleControl.Cone.Rough
open scoped ContDiff Topology InnerProductSpace

variable {A E Γ : Set Plane} {L δ θ T : ℝ} {f : Frame L}
  {tube : Tube f A E δ} {dom : Domain (interior A) Γ}
  {φ ψ : Plane → ℝ} {u g : Flow}

def complement (f : Frame L) (θ : ℝ) :=
  (fun x => f.point (θ+x)) '' Icc (3*L/4) L

theorem compact_complement (f : Frame L) (θ : ℝ) : IsCompact (complement f θ) :=
  isCompact_Icc.image (f.cp.comp (continuous_const.add continuous_id))

theorem distinct (tube : Tube f A E δ) (dom : Domain (interior A) Γ) :
    Disjoint (complement f 0) (complement f (L/2)) := by
  have hL := f.length
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ ⟨y,⟨hy,hy'⟩,he⟩
  change f.point (L/2+y) = f.point (0+x) at he
  have he' : f.point (y-L/2) = f.point x := by
    rw [← f.period (y-L/2),show y-L/2+L=L/2+y by ring,he,zero_add]
  rcases hx'.eq_or_lt with heq|h
  · have hh : f.point x = f.point 0 := by simpa only [heq,zero_add] using f.period 0
    have hn := point_injective tube dom
      (show y-L/2 ∈ Ico 0 L from ⟨by linarith,by linarith⟩)
      (left_mem_Ico.mpr hL) (he'.trans hh)
    linarith
  · have hn := point_injective tube dom
      (show y-L/2 ∈ Ico 0 L from ⟨by linarith,by linarith⟩)
      ⟨by linarith,h⟩ he'
    linarith

/-- Both slots of the auxiliary chart are ordinary oriented arclength
intervals. The second remains silent throughout this construction. -/
def arcs (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (θ : ℝ) :
    Arcs (interior A) (frontier (interior A)) := by
  have hL := f.length
  have hi : Icc (0:ℝ) (3*L/4) ∪ Icc (7*L/8) (15*L/16) ⊆ Ico 0 L := by
    rintro x (⟨h,h'⟩|⟨h,h'⟩) <;> constructor <;> linarith
  refine ⟨3*L/4,7*L/8,15*L/16,by linarith,by linarith,by linarith,
    fun x => f.point (θ+x),fun x => vector (f.n (θ+x)),
    f.smooth_point.comp (contDiff_const.add contDiff_id),
    vectorEquiv.contDiff.comp (f.smooth_normal.comp (contDiff_const.add contDiff_id)),
    (point_shift tube dom θ).mono hi,fun _ _ => point_on tube _,?_,?_⟩
  · intro x _
    have hd : HasDerivAt (fun r => f.point (θ+r)) (rotate (f.n (θ+x))) x := by
      simpa [Function.comp_def] using
        (f.dpoint (θ+x)).scomp x ((hasDerivAt_id' x).const_add θ)
    rw [hd.deriv]
    ext i
    fin_cases i <;> simp [rotate,vector]
  · intro x _
    obtain ⟨w⟩ := WallMotion.exists_motion dom
    have hx := point_on tube (θ+x)
    have hn := w.normal hx
    refine ⟨w.ψ,w.smooth,(w.wall _ hx).1,?_,Eventually.of_forall w.region,?_⟩
    · exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    · rw [hn,inv_one,one_smul,frame_normal tube w]

theorem arcs_align (tube : Tube f A E δ) (dom : Domain (interior A) Γ) (θ : ℝ) :
    AlignedFrame f (arcs tube dom θ) θ := by
  refine ⟨?_,fun _ _ => ⟨rfl,rfl⟩⟩
  change 3*L/4 < L
  linarith [f.length]

end SingleControl.PassiveTrace
