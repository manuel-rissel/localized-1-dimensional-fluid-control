module

public import SingleControl.CollarMotions
public import SingleControl.ConeFramePeriod
public import SingleControl.SeparateRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Alignment of the full periodic frame with the prescribed inlet arc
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

/-- The shift between the two arclength origins in physical space. -/
structure Aligned (f : Frame L) (c : Arcs Ω Γ) (θ : ℝ) : Prop where
  length : c.L < L
  point : ∀ y ∈ Icc 0 c.L, f.point (θ+y) = c.ξ y
  normal : ∀ y ∈ Icc 0 c.L, vector (f.n (θ+y)) = c.n y
  smooth : ∀ φ, Inlet.Trace c φ → ContDiff ℝ ∞ (fullTrace f θ φ)

private theorem align_aux {A : Set Plane} (t : Tube f A E δ) :
    ∀ Ω : Set Plane, interior A = Ω → Domain Ω Γ → ∀ c : Arcs Ω Γ, ∃ θ, Aligned f c θ := by
  rintro _ rfl dom c
  obtain ⟨θ,hθ⟩ := align_frame t dom c
  exact ⟨θ,hθ.1,fun y hy => (hθ.2 y hy).1,fun y hy => (hθ.2 y hy).2,
    fun _ => hθ.smooth⟩

theorem Band.align (b : Band f Ω E δ R) (dom : Domain Ω Γ) (c : Arcs Ω Γ) :
    ∃ θ, Aligned f c θ :=
  align_aux b.tube Ω b.regular dom c

def label (f : Frame L) (θ s : ℝ) := toIcoMod f.length 0 (s-θ)

theorem label_repeat (f : Frame L) (θ s : ℝ) : θ+label f θ s + toIcoDiv f.length 0 (s-θ) • L = s := by
  rw [add_assoc,label,toIcoMod_add_toIcoDiv_zsmul,add_sub_cancel]

theorem label_chart (f : Frame L) (θ s d : ℝ) :
    f.chart (θ+label f θ s) d = f.chart s d := by
  have hp : Function.Periodic (fun u => f.chart u d) L := fun y => by
    simp only [Frame.chart,f.period y,f.periodN y]
  have he := hp.zsmul (toIcoDiv f.length 0 (s-θ)) (θ+label f θ s)
  simpa only [label_repeat] using he.symm

namespace Aligned
variable (a : Aligned f c θ)

theorem window (a : Aligned f c θ) {y : ℝ} (hy : y ∈ Ioo 0 c.L) : y ∈ Ico 0 L :=
  ⟨hy.1.le,hy.2.trans a.length⟩

theorem exact_trace (a : Aligned f c θ) {y : ℝ} (hy : y ∈ Ioo 0 c.L) (φ : ℝ → ℝ) :
    fullTrace f θ φ (θ+y) = φ y := fullTrace_shift f θ φ (a.window hy)

theorem exact_deriv (a : Aligned f c θ) {y : ℝ} (hy : y ∈ Ioo 0 c.L) (φ : ℝ → ℝ) :
    deriv (fullTrace f θ φ) (θ+y) = deriv φ y := by
  have he : (fun x => fullTrace f θ φ (θ+x)) =ᶠ[𝓝 y] φ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact a.exact_trace hx φ
  rw [← he.deriv_eq,deriv_comp_const_add]

theorem deriv_label (a : Aligned f c θ) {s : ℝ} (hs : label f θ s ∈ Ioo 0 c.L)
    (φ : ℝ → ℝ) : deriv (fullTrace f θ φ) s = deriv φ (label f θ s) := by
  have he := (periodic_deriv (fullTrace_periodic f θ φ)).zsmul
    (toIcoDiv f.length 0 (s-θ)) (θ+label f θ s)
  rw [label_repeat] at he
  exact he.trans (a.exact_deriv hs φ)

theorem point_of_positive (a : Aligned f c θ) {s : ℝ} (hs : 0 < fullTrace f θ p.u s) :
    f.point s = c.ξ (label f θ s) := by
  have hl := Inlet.positive_preimage p hs (show p.u (label f θ s) = fullTrace f θ p.u s from rfl)
  have he := label_chart f θ s 0
  rw [f.at_wall,f.at_wall,a.point _ (Ioo_subset_Icc_self hl)] at he
  exact he.symm

end Aligned
end SingleControl.CollarWave
