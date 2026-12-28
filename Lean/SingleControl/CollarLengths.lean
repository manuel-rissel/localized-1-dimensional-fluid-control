module

public import SingleControl.CollarTiles
public import SingleControl.SignedGridJetOps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Size and measurability of the spatial grid pieces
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

theorem branch_cont (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (ht : K ⊆ Ioo B.low B.high) (θ : ℝ) :
    ContinuousOn (Aligned.branch θ B i) K :=
  continuousOn_const.add ((B.smooth i).continuousOn.mono ht)

theorem branch_inj (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (ht : K ⊆ Ioo B.low B.high) (θ : ℝ) :
    InjOn (Aligned.branch θ B i) K := by
  intro x hx y hy he
  exact (B.right _ (ht hx) i).symm.trans
    ((congrArg p.u (add_left_cancel he)).trans (B.right _ (ht hy) i))

theorem branch_measured (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (ht : K ⊆ Ioo B.low B.high) (θ : ℝ) (hm : MeasurableSet K) :
    MeasurableSet (Aligned.branch θ B i '' K) :=
  hm.image_of_continuousOn_injOn (branch_cont B i ht θ) (branch_inj B i ht θ)

theorem inverse_bound (B : Inlet.Band p t) (i : Inlet.Fibre p t)
    (hv : v ∈ Ioo B.low B.high) (hl : 0 < l) (hp : l ≤ |deriv p.u (B.a i v)|) :
    ‖deriv (B.a i) v‖ ≤ 1/l := by
  rw [Real.norm_eq_abs,le_div_iff₀ hl]
  have h := congrArg abs (B.inverse_slope i hv)
  rw [abs_mul,abs_one,mul_comm] at h
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq h

theorem branch_dist (B : Inlet.Band p t) (i : Inlet.Fibre p t) (θ : ℝ)
    (ht : K ⊆ Ioo B.low B.high) (hl : 0 < l)
    (hp : ∀ v ∈ K, l ≤ |deriv p.u (B.a i v)|) (hc : Convex ℝ K)
    (hu : u ∈ K) (hv : v ∈ K) :
    |Aligned.branch θ B i u - Aligned.branch θ B i v| ≤ (1/l) * |u-v| := by
  have hd := ((B.smooth i).differentiableOn (by simp))
  have h := hc.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hd.differentiableAt (isOpen_Ioo.mem_nhds (ht hx)))
    (fun x hx => inverse_bound B i (ht hx) hl (hp x hx)) hv hu
  simpa only [Real.norm_eq_abs,Aligned.branch,add_sub_add_left_eq_sub] using h

theorem cell_dist (B : Inlet.Band p t) (i : Inlet.Fibre p t) (θ : ℝ)
    (ht : K ⊆ Ioo B.low B.high) (hl : 0 < l)
    (hp : ∀ v ∈ K, l ≤ |deriv p.u (B.a i v)|) (hh : 0 < h)
    (hk : meshCell h k ⊆ K) (hs : s ∈ Aligned.branch θ B i '' meshCell h k) :
    |s - Aligned.branch θ B i (meshLevel h k)| ≤ (Real.pi/l)*h := by
  obtain ⟨v,hv,rfl⟩ := hs
  exact (branch_dist B i θ (hk.trans ht) hl (fun _ hv => hp _ (hk hv))
    (convex_Ico _ _) hv (level_center hh k)).trans
      ((mul_le_mul_of_nonneg_left (cell_radius hv) (by positivity : 0 ≤ 1/l)).trans_eq
        (by ring))

end SingleControl.CollarWave
