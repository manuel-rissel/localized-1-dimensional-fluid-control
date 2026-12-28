module

public import SingleControl.CollarRectangles
public import SingleControl.CalibrationDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Taylor expansion of projected height from the original arclength label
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

namespace Projection
variable (P : Projection w z f R)

def depth (x : Plane) := (P.P x).2

theorem depth_zero (hr : 0 < R) (s : ℝ) : P.depth (f.point s) = 0 := by
  have he := P.phase s 0 (by simpa using (show 0 < R/4 by linarith))
  simp only [Frame.chart,zero_smul,sub_zero,mul_zero] at he
  rw [depth,he]

theorem depth_normal (hr : 0 < R) (s : ℝ) : f.normal P.depth s = -z.ρ s := by
  have hd : ContDiff ℝ ∞ P.depth := P.smP.snd
  have h₁ := (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (f.dd s 0)
  have h₂ : HasDerivAt (fun d => z.ρ s*d) (z.ρ s) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_mul _).congr_deriv (mul_one _)
  have he : P.depth ∘ f.chart s =ᶠ[𝓝 (0:ℝ)] (fun d => z.ρ s*d) := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by simpa using (show 0 < R/4 by linarith) : |(0:ℝ)| < R/4))] with d hd
    simp [depth,P.phase s d hd]
  have h := h₁.unique (h₂.congr_of_eventuallyEq he)
  simp only [Frame.chart,zero_smul,sub_zero,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

theorem linear_depth (band : Band f Ω E δ R) (_hM : 0 ≤ M) (hT : 0 < T) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, f.point s ∈ closure Ω →
    ∀ y ∈ closure Ω, ‖y-f.point s‖ ≤ M*h →
    |P.depth y - (-dot (y-f.point s) (f.n s))*z.ρ s| ≤ T*h := by
  have hd : ContDiff ℝ ∞ P.depth := P.smP.snd
  obtain ⟨C,hC,h⟩ := Calibration.taylor band.tube.compact hd
  filter_upwards [eventually_small,below_eventually (C*M^2) hT] with h' hh h₁
  intro s hs y hy he
  have h₂ := h _ hs _ hy
  rw [P.depth_zero band.positive,sub_zero,Calibration.tangent_zero f hd
    (P.depth_zero band.positive),P.depth_normal band.positive,mul_neg,← neg_mul] at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) he 2) hC).trans ?_)
  rw [show C*(M*h')^2 = C*M^2*h'*h' by ring]
  exact mul_le_mul_of_nonneg_right h₁.le hh.1.le

theorem scaled_depth (hh : 0 < h) (x : Plane) : P.depth x = h*(P.scaled h x).2 := by
  simp only [depth,scaled,Prod.smul_snd,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]

end Projection
end SingleControl.CollarWave
