module
public import SingleControl.SignedGridFamily
public import SingleControl.CollarReady
public import SingleControl.CollarIncoming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The same background lift in centered arclength coordinates -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}


theorem centered_setup (dom : Domain (interior A) Γ) (tube : Tube f A E δ)
    (a : Aligned f c θ) (hy : ProfileLift p Y) (hφ : Inlet.Trace c φ) :
    ∃ v₀ : Setup f c p φ, v₀.θ = θ ∧ v₀.Y₀ = Y := by
  obtain ⟨V,hV,he,hf⟩ := hy.cartesian dom
  obtain ⟨M,hM⟩ := field_of_profile dom hy hV he
  obtain ⟨ζ,hζ,hw,hin,hoff⟩ := full_extension_data tube dom a.frame hφ
  obtain ⟨ho,hq⟩ := trace_value dom hφ hin hoff
  have hq' := (Cone.Inlet.trace_Lp hφ).coeFn_toLp
  exact ⟨⟨θ,Y,V,M,ζ,_,a.frame,hy,hM,he,hf,hζ,hw,hin,hoff,ho,hq',hq'.trans hq⟩,rfl,rfl⟩

theorem centered_data (dom : Domain (interior A) Γ) (hA : closure (interior A) = A)
    (hy : ProfileLift p Y) (hφ : Inlet.Trace c φ) :
    ∃ (L : ℝ) (f : Frame L) (E : Set Plane) (δ R : ℝ) (v₀ : Setup f c p φ),
      v₀.Y₀ = Y ∧ Band f (interior A) E δ R ∧ Tube f A E δ ∧
        Aligned f c v₀.θ ∧ 0 < v₀.θ ∧ v₀.θ+c.L < L := by
  obtain ⟨L,f,E,δ,R,θ,band,tube,a,_,hθ,hl⟩ := centered_band dom c hA
  obtain ⟨v₀,rfl,he⟩ := centered_setup dom tube a hy hφ
  exact ⟨L,f,E,δ,R,v₀,he,band,tube,a,hθ,hl⟩

end SingleControl.Signed
