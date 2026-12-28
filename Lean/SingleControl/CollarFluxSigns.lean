module

public import SingleControl.CollarOrigin
public import SingleControl.CalibrationWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The sign of the passive injection and the positive level windows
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

theorem Aligned.frame {A : Set Plane} {c : Arcs (interior A) Γ}
    (a : Aligned f c θ) : AlignedFrame f c θ :=
  ⟨a.length,fun s hs => ⟨a.point s hs,a.normal s hs⟩⟩

theorem centered_band {A : Set Plane} (dom : Domain (interior A) Γ) (c : Arcs (interior A) Γ)
    (hA : closure (interior A) = A) :
    ∃ (L : ℝ) (f : Frame L) (E : Set Plane) (δ R θ : ℝ),
      Band f (interior A) E δ R ∧ Tube f A E δ ∧ Aligned f c θ ∧ AlignedFrame f c θ ∧
      0 < θ ∧ θ+c.L < L := by
  obtain ⟨L,f,E,δ,R,θ,b,a,hθ,hl⟩ := centered_frame dom c
  exact ⟨L,f,E,δ,R,θ,b,hA ▸ b.tube,a,a.frame,hθ,hl⟩

variable {V : Plane → Plane}

theorem Aligned.positive_flux (a : Aligned f c θ) (hV : InletFlux p V)
    (hs : 0 < fullTrace f θ p.u s) : f.flux (-V) s = fullTrace f θ p.u s := by
  have hl := Inlet.positive_preimage p hs (show p.u (label f θ s) = fullTrace f θ p.u s from rfl)
  have hn : f.n (θ+label f θ s) = f.n s := by
    have he := f.periodN.zsmul (toIcoDiv f.length 0 (s-θ)) (θ+label f θ s)
    rw [label_repeat] at he
    exact he.symm
  have h₀ := a.normal _ (Ioo_subset_Icc_self hl)
  rw [hn] at h₀
  have he := hV _ hl
  rw [← h₀] at he
  rw [Frame.flux,a.point_of_positive hs,Pi.neg_apply]
  change _ = p.u (label f θ s)
  simpa [Transit.dot,dot,vector,mul_comm,add_comm] using congrArg Neg.neg he

/-- The passive packet has physical drift −V for positive preparation
b. Its level agrees with p.u on every active window. -/
theorem Aligned.windows (a : Aligned f c θ) (hV : InletFlux p V) {ι : Type}
    {A : ℝ} {u : ι → ℝ} {g : ι → ℝ → ℝ}
    (hw : Calibration.Windows L h A (fullTrace f θ p.u) u g) (hu : ∀ i, A*h < u i) :
    Calibration.Windows L h A (f.flux (-V)) u g := by
  refine ⟨hw.period,hw.width,hw.nn,hw.smooth,hw.periodic,hw.unique,hw.level,?_,
    hw.amplitude,hw.slope,hw.curvature⟩
  intro i s hs
  have hc := hw.close i s hs
  rw [a.positive_flux hV (by linarith [(abs_le.mp hc).2,hu i] : 0 < fullTrace f θ p.u s)]
  exact hc

end SingleControl.CollarWave
