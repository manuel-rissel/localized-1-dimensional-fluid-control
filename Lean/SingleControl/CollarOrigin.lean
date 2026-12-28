module

public import SingleControl.CollarAlign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Centering the whole inlet in one complete arclength period
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}
variable {dom : Domain Ω Γ} {w : WallMotion dom}

def shifted (f : Frame L) (r : ℝ) : Frame L where
  point s := f.point (s+r)
  n s := f.n (s+r)
  k s := f.k (s+r)
  length := f.length
  period s := by dsimp only; rw [add_right_comm,f.period]
  periodN s := by dsimp only; rw [add_right_comm,f.periodN]
  periodK s := by dsimp only; rw [add_right_comm,f.periodK]
  unit s := f.unit _
  dpoint s := by
    simpa [Function.comp_def] using (f.dpoint (s+r)).scomp s ((hasDerivAt_id' s).add_const r)
  dn s := by
    simpa [Function.comp_def] using (f.dn (s+r)).scomp s ((hasDerivAt_id' s).add_const r)
  smoothK := f.smoothK.comp (contDiff_id.add contDiff_const)

theorem shift_orbit (hw : WallOrbit w f) (r : ℝ) : WallOrbit w (shifted f r) := by
  refine ⟨?_,fun s => hw.normal _,?_,?_⟩
  · obtain ⟨x,hx⟩ := hw.runs
    refine ⟨w.path x r,funext ?_⟩
    intro s
    change f.point (s+r) = _
    rw [hx,w.path_add]
  · rw [hw.wall]
    exact Subset.antisymm (by
      rintro _ ⟨s,rfl⟩
      exact ⟨s-r,by simp [shifted]⟩) (by rintro _ ⟨s,rfl⟩; exact ⟨s+r,rfl⟩)
  intro s hs t ht he
  have hi := hw.shift (s := s+r) (t := t+r) he t 0
  rw [show t+(s+r-(t+r)) = s by ring,f.at_wall,f.at_wall] at hi
  exact hw.inj hs ht hi

theorem Aligned.shift (a : Aligned f c θ) (r : ℝ) : Aligned (shifted f (θ-r)) c r := by
  refine ⟨a.length,fun y hy => ?_,fun y hy => ?_,?_⟩
  · change f.point (r+y+(θ-r)) = _
    rw [show r+y+(θ-r) = θ+y by ring,a.point _ hy]
  · change vector (f.n (r+y+(θ-r))) = _
    rw [show r+y+(θ-r) = θ+y by ring,a.normal _ hy]
  intro φ hφ
  have he : fullTrace (shifted f (θ-r)) r φ =
      fullTrace f θ φ ∘ (fun s => s+(θ-r)) := by
    funext s
    simp only [fullTrace,Function.comp_apply,show s+(θ-r)-θ = s-r by ring]
  rw [he]
  exact (a.smooth _ hφ).comp (contDiff_id.add contDiff_const)

theorem centered_frame (dom : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ (L : ℝ) (f : Frame L) (E : Set Plane) (δ R θ : ℝ),
      Band f Ω E δ R ∧ Aligned f c θ ∧ 0 < θ ∧ θ+c.L < L := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  obtain ⟨L,f,hw⟩ := frame_exists w
  obtain ⟨_,_,_,b⟩ := band_of_orbit hw
  obtain ⟨s,a⟩ := b.align dom c
  let θ := (L-c.L)/2
  obtain ⟨E,δ,R,b'⟩ := band_of_orbit (shift_orbit hw (s-θ))
  exact ⟨L,_,E,δ,R,θ,b',a.shift θ,by unfold θ;linarith [a.length],by unfold θ;linarith [a.length]⟩

end SingleControl.CollarWave
