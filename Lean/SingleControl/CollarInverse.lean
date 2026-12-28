module

public import SingleControl.CollarInitial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform conversion of scaled displacement back to physical distance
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

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate

variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

variable {q : Window B U u} {e : Persistent dom B F U} {j : Inlet.Fibre p t}
  {m : Cut.OutwardLift p Y} {κ σ v : ℝ} {a : Aligned f c θ} {band : Band f Ω E δ R}
  {W G' : List (Leg q.levels)}

namespace Window
variable (q : Window B U u) (e : Persistent dom B F U) (a : Aligned f c θ)
  (band : Band f Ω E δ R)

include e in
theorem slopes : ∃ l > 0, ∃ M > 0, ∀ i, ∀ v ∈ Icc q.left q.right,
    |deriv p.u (B.a i v)| ∈ Icc l M := by
  let := Classical.choice (finite_branches B)
  let G := fun i v => |deriv p.u (B.a i v)|
  let S := ⋃ i, G i '' Icc q.left q.right
  have hs : IsCompact S := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (((smooth_deriv p.smooth_u).continuous.comp_continuousOn
      ((B.smooth i).continuousOn.mono (q.inside.trans e.inside))).abs)
  have hp : ∀ v ∈ S, 0 < (id v : ℝ) := by
    intro v hv
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hv
    exact abs_pos.mpr (B.slope_ne i (e.inside (q.inside hy)))
  obtain ⟨l,hl,hl'⟩ := hs.exists_forall_le' continuousOn_id hp
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨l,hl,|M|+1,by positivity,?_⟩
  intro i v hv
  have he : G i v ∈ S := mem_iUnion.mpr ⟨i,v,hv,rfl⟩
  refine ⟨hl' _ he,?_⟩
  have hx : |G i v| ≤ M := hM _ he
  exact (le_abs_self _).trans (hx.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

def inverseSite (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (y : Plane) : Plane := f.chart (θ + B.a i y.1) (y.2 / |deriv p.u (B.a i y.1)|)

theorem inverse_smooth (hs : U ⊆ Ioo B.low B.high) (i : Inlet.Fibre p t) (f : Frame L)
    (θ : ℝ) (D : Set Plane) (hd : ∀ y ∈ D, y.1 ∈ U) :
    ContDiffOn ℝ ∞ (inverseSite f θ B i) D := by
  have ha := ((B.smooth i).mono hs).comp contDiff_fst.contDiffOn hd
  have hn := (smooth_deriv p.smooth_u).comp_contDiffOn ha
  have he := hn.abs (fun y hy => B.slope_ne i (hs (hd y hy)))
  have ht := (contDiffOn_const (c := θ)).add ha
  exact (f.smooth_point.comp_contDiffOn ht).sub
    ((contDiff_snd.contDiffOn.div he (fun y hy => abs_ne_zero.mpr (B.slope_ne i (hs (hd y hy))))).smul
      (f.smooth_normal.comp_contDiffOn ht))

theorem inverse_position (a : Aligned f c θ) (hv : v ∈ Ioo B.low B.high) (hh : 0 < h)
    (i : Inlet.Fibre p t) (d : ℝ) :
    inverseSite f θ B i (h • position B i h v d) = site B i v d := by
  simp only [inverseSite,position,Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ hh.ne',
    mul_div_cancel_left₀ _ (abs_ne_zero.mpr (B.slope_ne i hv))]
  exact a.site B i hv d

end Window
end SingleControl.CollarWave
