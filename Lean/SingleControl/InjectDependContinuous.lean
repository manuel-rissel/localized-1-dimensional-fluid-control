module
public import SingleControl.InjectDependParameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint continuity of the outgoing vorticity -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


theorem wall_continuous {I : Type*} [TopologicalSpace I] {α : I → ℝ → ℝ}
    {u : I → Scalar Ω} {f : I → ℝ → H Ω} {v : I → ℝ → Scalar Ω}
    (hψ : ContDiff ℝ ∞ ψ) (hS : 0 < S)
    (hs : ∀ i, ContDiff ℝ ∞ (α i)) (hk : ∀ i, tsupport (α i) ⊆ Ioo 0 S)
    (ht : ∀ k, Continuous fun p : I × ℝ => iteratedDeriv k (α p.1) p.2)
    (hu : Continuous u) (hf : ∀ i, MemLp (f i) 2 τ)
    (hc : ∀ i, Tendsto (fun j => work S (f j-f i)) (𝓝 i) (𝓝 0))
    (hz : ∀ i, ∃ G, Vorticity dom S (u i) (f i) (fun t x => α i t*ψ x) (v i) G) :
    Continuous fun i => v i S := by
  obtain ⟨d,hd,h₀,hb⟩ := amplitude_distance S hs ht
  have ha₀ (i) : α i 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hk i h).1)
  have ha₁ (i) : α i S = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hk i h).2)
  have ha (j i) : Amplitude S (α j-α i) (deriv (α j-α i)) := by
    have h : ContDiff ℝ ∞ (α j-α i) := (hs j).sub (hs i)
    exact ⟨by rw [Pi.sub_apply,ha₀,ha₀,sub_zero],fun t _ =>
      (h.differentiable (by simp) t).hasDerivAt,(smooth_deriv h).continuous.continuousOn⟩
  rw [continuous_iff_continuousAt]
  intro i
  obtain ⟨G,hG⟩ := hz i
  obtain ⟨C,hC,h⟩ := hG.difference hψ (hs i).continuous.continuousOn hS (hf i)
  have hd' := (hd i).tendsto i
  rw [h₀] at hd'
  have hw : Tendsto (fun j => Real.sqrt (C*(‖u j-u i‖^2 + d j i^2 + 2*work S (f j-f i))))
      (𝓝 i) (𝓝 0) := by
    simpa using (((((hu.tendsto i).sub_const (u i)).norm.pow 2).add
      (hd'.pow 2)).add ((hc i).const_mul 2) |>.const_mul C).sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hd'.eventually (gt_mem_nhds zero_lt_one)] with j hj
  obtain ⟨G,hG⟩ := hz j
  exact Real.le_sqrt_of_sq_le (h hG (hf j) (ha j i)
    ((ha₁ j).trans (ha₁ i).symm) (hb j i) (le_of_lt hj))

end SingleControl.Injection
