module

public import SingleControl.ConeFrameTube
public import SingleControl.PulseVelocity
public import Boundary.SteadyExtension
public import Boundary.UnconditionalLifts
public import SingleControl.WavePacketRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-sided normal chart for physical harmonic waves
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 600000

open SingleControl.Cone.Rough Planar.ArcControl

variable {L δ R : ℝ} {Ω Γ E : Set Plane} {dom : Domain Ω Γ}
  {w : WallMotion dom} {f : Frame L}

structure Band (f : Frame L) (Ω E : Set Plane) (δ R : ℝ) : Prop where
  tube : Tube f (closure Ω) E δ
  regular : interior (closure Ω) = Ω
  positive : 0 < R
  small : R < δ
  jac : ∀ s d, |d| ≤ R → 0 < f.J s d
  side : ∀ s d, |d| ≤ R → (f.chart s d ∈ Ω ↔ 0 < d)
  embedding : InjOn f.map (Ico 0 L ×ˢ Icc (-R) R)

theorem band_of_orbit (r : WallOrbit w f) :
    ∃ E δ R, Band f Ω E δ R := by
  obtain ⟨E,δ,t⟩ := r.tube
  obtain ⟨S,hS⟩ := r.regular
  obtain ⟨D,hD,he⟩ := r.embedding
  let R := min (δ/2) (min S D)
  have hp : 0 < R := lt_min (half_pos t.depth) (lt_min hS.positive hD)
  have hδ : R < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self t.depth)
  have hs : R ≤ S := (min_le_right _ _).trans (min_le_left _ _)
  have hd : R ≤ D := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨E,δ,R,t,regular_open w,hp,hδ,fun s d h => hS.jac s d (h.trans hs),
    fun s d h => hS.side s d (h.trans hs),he.mono ?_⟩
  intro z hz
  exact ⟨hz.1,Icc_subset_Icc (neg_le_neg hd) hd hz.2⟩

theorem band_exists (dom : Domain Ω Γ) :
    ∃ (L : ℝ) (f : Frame L) (E : Set Plane) (δ R : ℝ), Band f Ω E δ R := by
  obtain ⟨w⟩ := WallMotion.exists_motion dom
  obtain ⟨L,f,r⟩ := frame_exists w
  exact ⟨L,f,band_of_orbit r⟩

/-- Signed depth is kept unscaled in this open chart. -/
def shell (f : Frame L) (R : ℝ) := f.map '' (univ ×ˢ Ioo (-R) R)

namespace Band
variable (t : Band f Ω E δ R)
include t

theorem shell_open : IsOpen (shell f R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨s,d⟩,⟨-,hd⟩,rfl⟩
  have hJ := t.jac s d (abs_lt.mpr hd).le
  change f.map '' _ ∈ 𝓝 (f.chart s d)
  rw [← (frame_local_inverse f hJ).1]
  exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hd⟩)

theorem chart_core {s d : ℝ} (hd : |d| ≤ R) (he : f.chart s d ∈ E) : False := by
  have hx : E ⊆ Ω := by
    rw [← t.regular,t.tube.part]
    exact subset_union_right
  have hp := (t.side s d hd).mp (hx he)
  have hδ : d < δ := ((le_abs_self _).trans hd).trans_lt t.small
  exact Set.disjoint_left.mp t.tube.disjoint
    ⟨(toIcoMod f.length 0 s,d),⟨toIcoMod_mem_Ico' _ _,hp,hδ⟩,reduce_label f _ _⟩ he

theorem same_depth {s d u e : ℝ} (hd : |d| ≤ R) (he : |e| ≤ R)
    (h : f.chart s d = f.chart u e) :
    toIcoMod f.length 0 s = toIcoMod f.length 0 u ∧ d = e := by
  have h₀ : (toIcoMod f.length 0 s,d) = (toIcoMod f.length 0 u,e) :=
    t.embedding ⟨toIcoMod_mem_Ico' _ _,abs_le.mp hd⟩ ⟨toIcoMod_mem_Ico' _ _,abs_le.mp he⟩
      ((reduce_label f s d).trans (h.trans (reduce_label f u e).symm))
  exact Prod.mk.inj h₀

end Band
end SingleControl.CollarWave
