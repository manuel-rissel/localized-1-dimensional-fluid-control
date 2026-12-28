module

public import SingleControl.CollarLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Upper bound for the integrated wall targets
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

variable {b₁ : ℝ → ℝ} {p₁ : Calibration.Preparation b₁}
  {r₁ R₁ gain B₁ B₂ O : ℝ} {V : Plane → Plane}

open Signed MeasureTheory
variable {χ : ℝ → ℝ} {k : ℤ} {K₀ : Set ℝ}

theorem cell_upper {J : Set ℝ} {x : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hj : ∀ s ∈ J, |s-x| ≤ r*h) (hm : ∀ s ∈ J, |ψ s| ≤ M) :
    |∫ s in J, ψ s| ≤ (2*r*M)*h := by
  have hi : J ⊆ Icc (x-r*h) (x+r*h) := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hj s hs)
    exact ⟨by linarith,by linarith⟩
  have hv : volume.real J ≤ 2*r*h := by
    apply (measureReal_mono hi (isCompact_Icc.measure_lt_top.ne)).trans
    rw [Real.volume_real_Icc_of_le (by linarith [mul_nonneg hr hh.le])]
    exact le_of_eq (by ring)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := ψ)
    ((measure_mono hi).trans_lt isCompact_Icc.measure_lt_top)
    (fun s hs => (Real.norm_eq_abs _).trans_le (hm s hs))
  rw [Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hv hM).trans_eq (by ring))

theorem cell_size (hθ : 0 < θ) (hL : θ + c.L < L)
    (hk : K ⊆ q.levels) (e : Persistent dom B F U)
    (hl : 0 < l) (hb : ∀ i, ∀ v ∈ K, |deriv p.u (B.a i v)| ∈ Icc l Q)
    (hM : 0 ≤ M) (hm : ∀ s ∈ Ico (0:ℝ) L, |ψ s| ≤ M)
    (G : LevelGrid K₀ K h) (i : Inlet.Fibre p t) (hcell : k ∈ G.cells) :
    |∫ s in cellRegion θ B h i k, ψ s| ≤ (2*(Real.pi/l)*M)*h := by
  have hi := hk.trans (q.sub.trans e.inside)
  have he {s : ℝ} := cell_dist (s := s) B i θ hi hl (fun v hv => (hb i v hv).1) G.pos (G.keep _ hcell)
  exact cell_upper G.pos (by positivity) hM (fun _ hs => he hs)
    (fun s hs => hm _ (region_inside hθ hL ((G.keep _ hcell).trans hi) i hs))

end SingleControl.CollarWave
