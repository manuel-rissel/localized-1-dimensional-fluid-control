module

public import SingleControl.CollarCells
public import SingleControl.CalibrationTiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Regular branches in a single period with the seam off the inlet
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

variable {H₀ : Set ℝ} {V₀ : ℝ}

variable {l g Q α β μ τ ν σ₁ σ₂ σ₃ M₁ M₂ M₃ M₄ M₅ : ℝ}
  {b₀ : ↥F → ℝ} {A₁ A₂ : List (Action w f Ω)} {J : Plane → Prop}

variable {r₀ : ℝ} {o : Signed.OutsideData m q e a r₀}

variable {ξ H₁ : ℝ}

variable {ι : Type} {A₀ : ι → ℝ → ℝ} {μ₀ : ℝ → ℝ} {C₀ : Inlet.Fibre p t → Prop}


variable {ψ φ : ℝ → ℝ}

theorem representative (h : Function.Periodic φ L) (f : Frame L) (s : ℝ) :
    φ (toIcoMod f.length 0 s) = φ s := by
  have h' := h.zsmul (toIcoDiv f.length 0 s) (toIcoMod f.length 0 s)
  rw [toIcoMod_add_toIcoDiv_zsmul] at h'
  exact h'.symm

theorem representative_mem (f : Frame L) (s : ℝ) : toIcoMod f.length 0 s ∈ Ico 0 L := by
  simpa only [zero_add] using toIcoMod_mem_Ico f.length 0 s

theorem representative_eq (f : Frame L) (hs : s ∈ Ico 0 L) : toIcoMod f.length 0 s = s :=
  (toIcoMod_eq_self f.length).mpr (by simpa only [zero_add] using hs)

theorem label_self (a : Aligned f c θ) (hs : s ∈ Ioo 0 c.L) :
    label f θ (θ+s) = s := by
  rw [label,add_sub_cancel_left]
  exact representative_eq f (a.window hs)

theorem label_rep (f : Frame L) (θ s : ℝ) :
    label f θ (toIcoMod f.length 0 s) = label f θ s := by
  unfold label
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul f.length 0 s]
  rw [add_sub_right_comm,toIcoMod_add_zsmul]

theorem branch_mem (hθ : 0 < θ) (hL : θ + c.L < L) (hv : v ∈ Ioo B.low B.high)
    (i : Inlet.Fibre p t) : Aligned.branch θ B i v ∈ Ioo 0 L := by
  have hi := Aligned.interior B i hv
  exact ⟨add_pos hθ hi.1, (add_lt_add_right hi.2 θ).trans hL⟩

theorem centered_label (f : Frame L) (hθ : 0 < θ) (hL : θ + c.L < L)
    (hs : s ∈ Ico 0 L) (hl : label f θ s ∈ Ioo 0 c.L) : θ + label f θ s = s := by
  have ht : θ + label f θ s ∈ Ico 0 L := ⟨(add_pos hθ hl.1).le,
    (add_lt_add_right hl.2 θ).trans hL⟩
  have he := congrArg (toIcoMod f.length 0) (label_repeat f θ s)
  rwa [toIcoMod_add_zsmul,representative_eq f ht,representative_eq f hs] at he

theorem centered_cover (f : Frame L) (hθ : 0 < θ) (hL : θ + c.L < L)
    (hs : s ∈ Ico 0 L) (hv : v ∈ Ioo B.low B.high)
    (he : fullTrace f θ p.u s = v) : ∃! i, Aligned.branch θ B i v = s := by
  obtain ⟨i,hi⟩ := B.cover v hv (label f θ s) he
  have hx : Aligned.branch θ B i v = s := by
    rw [Aligned.branch,hi]
    exact centered_label f hθ hL hs (Inlet.positive_preimage p (B.positive.trans hv.1) he)
  exact ⟨i,hx,fun j hj => B.distinct _ hv (add_left_cancel (hj.trans hx.symm))⟩

theorem branch_label (a : Aligned f c θ) (hv : v ∈ Ioo B.low B.high)
    (i : Inlet.Fibre p t) : label f θ (Aligned.branch θ B i v) = B.a i v :=
  label_self a (Aligned.interior B i hv)

theorem branch_value (a : Aligned f c θ) (hv : v ∈ Ioo B.low B.high) (i : Inlet.Fibre p t) :
    fullTrace f θ p.u (Aligned.branch θ B i v) = v :=
  (a.exact_trace (Aligned.interior B i hv) p.u).trans (B.right _ hv _)

theorem branch_slope (a : Aligned f c θ) (hv : v ∈ Ioo B.low B.high)
    (i : Inlet.Fibre p t) :
    deriv (fullTrace f θ p.u) (Aligned.branch θ B i v) = deriv p.u (B.a i v) :=
  a.exact_deriv (Aligned.interior B i hv) p.u

end SingleControl.CollarWave
