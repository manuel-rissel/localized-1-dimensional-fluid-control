module

public import SingleControl.CollarFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Freezing reciprocal slopes at the arclength grid centres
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

theorem reciprocal_uniform (B : Inlet.Band p t) (hc : IsCompact K)
    (hk : K ⊆ Ioo B.low B.high) (hT : 0 < T) (τ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, ∀ v ∈ K, ∀ v' ∈ K, |v-v'| ≤ τ*h →
      |1 / (|deriv p.u (B.a i v')|) - 1 / (|deriv p.u (B.a i v)|)| ≤ T := by
  let := Classical.choice (finite_branches B)
  apply eventually_all.mpr
  intro i
  have ht := ((smooth_deriv p.smooth_u).continuous.comp_continuousOn
    ((B.smooth i).continuousOn.mono hk)).abs
  have hf := (continuousOn_const (c := (1:ℝ))).div ht
    (fun _ hv => abs_ne_zero.mpr (B.slope_ne i (hk hv)))
  obtain ⟨ρ,hρ,hf'⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf) T hT
  filter_upwards [below_eventually τ hρ] with h hh
  intro v hv v' hv' he
  have hd : dist v' v < ρ := by rw [Real.dist_eq,abs_sub_comm]; exact he.trans_lt hh
  exact (Real.dist_eq _ _).symm.trans_le (hf' _ hv' _ hv hd).le

/-- A label on an active spatial window only uses one inverse branch
and its grid centre. The other branches retain their amplitudes and
their target projected heights are zero. -/
def CellLabels (f : Frame L) (θ : ℝ) (B : Inlet.Band p t) (K : Set ℝ)
    (C₀ : Inlet.Fibre p t → Prop) (τ h : ℝ) (A₀ : ι → ℝ → ℝ) (μ : ℝ → ℝ) :=
  ∀ s j, A₀ j s ≠ 0 →
    ∃ i, ∃ v ∈ K, ∃ k : ℤ, (k:ℝ)*(2*Real.pi)*h ∈ K ∧
      |v - k*(2*Real.pi)*h| ≤ τ*h ∧ label f θ s = B.a i v ∧
      (C₀ i → μ s = 1 / |deriv p.u (B.a i (k*(2*Real.pi)*h))|) ∧
      (¬ C₀ i → μ s = 0)

theorem location_of_label (hs : label f θ s = B.a i v) :
    f.point s = f.point (Aligned.branch θ B i v) ∧
    f.n s = f.n (Aligned.branch θ B i v) := by
  rw [Aligned.branch,← hs]
  have h (g : ℝ → Plane) (hp : Function.Periodic g L) :
      g s = g (θ+label f θ s) := by
    have he := hp.zsmul (toIcoDiv f.length 0 (s-θ)) (θ+label f θ s)
    rwa [label_repeat] at he
  exact ⟨h _ f.period,h _ f.periodN⟩

theorem cell_labels (B : Inlet.Band p t) (hc : IsCompact K) (hk : K ⊆ Ioo B.low B.high)
    (hT : 0 < T) (τ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {ι : Type} {A₀ : ι → ℝ → ℝ} {μ : ℝ → ℝ},
      CellLabels f θ B K C₀ τ h A₀ μ → Labels f θ B K C₀ τ T h A₀ μ := by
  filter_upwards [eventually_small,reciprocal_uniform B hc hk hT τ] with h hh he
  intro ι g μ h₀ s j hj
  obtain ⟨i,v,hv,k,hk,h₁,h₂,h₃,h₄⟩ := h₀ s j hj
  obtain ⟨hp,hn⟩ := location_of_label h₂
  refine ⟨i,v,hv,hp,hn,⟨k,?_⟩,fun h' => ?_,fun h' => ?_⟩
  · rw [div_sub' hh.1.ne',mul_comm h,abs_div,abs_of_pos hh.1]
    exact (div_le_iff₀ hh.1).mpr h₁
  · rw [h₃ h']
    exact he _ _ hv _ hk h₁
  · rw [h₄ h',abs_zero]
    exact hT.le

end SingleControl.CollarWave
