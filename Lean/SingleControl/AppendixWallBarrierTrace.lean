module
public import SingleControl.AppendixWallBarrier

/-! # The pointwise barrier from almost-everywhere wall data -/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Real
variable {Ω Γ : Set Plane} {κ S ρ M α R C : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}
  {φ ψ : Plane → ℝ} {x : Plane}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)

variable {L : ℝ} {γ : ℝ → Plane}

private theorem on_wall (hγ : Continuous γ) (hL : 0 < L)
    (hc : frontier Ω ⊆ γ '' Icc 0 L) (hφ : Continuous φ)
    (hf : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) L), |φ (γ t)| ≤ M ∧
      (‖vector (γ t) - vector x‖ < R → φ (γ t) = 0)) :
    ∀ y ∈ frontier Ω, |φ y| ≤ M ∧ (‖vector y - vector x‖ < R → φ y = 0) := by
  let u := φ ∘ γ
  let d := fun t => ‖vectorEquiv (γ t) - vector x‖
  have hu : Continuous u := hφ.comp hγ
  have hd : Continuous d := ((vectorEquiv.continuous.comp hγ).sub continuous_const).norm
  have h₁ : (fun t => max M |u t|) =ᵐ[volume.restrict (Icc (0:ℝ) L)] fun _ => M :=
    hf.mono fun _ h => max_eq_left h.1
  have h₂ : (fun t => max 0 (R - d t) * u t) =ᵐ[volume.restrict (Icc (0:ℝ) L)] fun _ => 0 := by
    filter_upwards [hf] with t ht
    rcases lt_or_ge (d t) R with h|h
    · rw [show u t = 0 from ht.2 h,mul_zero]
    rw [max_eq_left (sub_nonpos.mpr h),zero_mul]
  intro y hy
  obtain ⟨t,ht,rfl⟩ := hc hy
  have hb := Measure.eqOn_Icc_of_ae_eq volume hL.ne h₁
    (continuous_const.max hu.abs).continuousOn continuousOn_const ht
  have hz := Measure.eqOn_Icc_of_ae_eq volume hL.ne h₂
    ((continuous_const.max (continuous_const.sub hd)).mul hu).continuousOn continuousOn_const ht
  exact ⟨(le_max_right M |u t|).trans_eq hb,fun h => (mul_eq_zero.mp hz).resolve_left
    (lt_max_of_lt_right (sub_pos.mpr (show d t < R from h))).ne'⟩

theorem pass_barrier_ae {c : ℝ} (dom : Domain Ω Γ) (p : WallPath κ S D z W f)
    (hk : 0 < κ) (hS : 0 ≤ S) (hz : z 0 = 0) (hM : 0 ≤ M)
    (hγ : Continuous γ) (hL : 0 < L) (hwall : frontier Ω ⊆ γ '' Icc 0 L)
    (hf : ∀ᵐ t ∂τ, ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) L),
      |f t (γ s)| ≤ M ∧ (‖vector (γ s) - vector x‖ < R → f t (γ s) = 0))
    (hρ : 0 < ρ) (hd : κ*S ≤ ρ^2) (hD : (∫ t in (0:ℝ)..S, ‖D t‖) ≤ C*ρ)
    (hx : x ∈ Ω) (hc : PointValue (z S) x c) :
    |c| ≤ 4*M * exp (1+C-R/(2*ρ)) := by
  refine pass_barrier dom p hk hS hz hM ?_ hρ hd hD hx ?_ hc
  · filter_upwards [hf,p.gradient] with t ht hg
    exact fun y hy => (on_wall hγ hL hwall hg.1.continuous ht y hy).1
  filter_upwards [hf,p.gradient] with t ht hg
  exact fun y hy => (on_wall hγ hL hwall hg.1.continuous ht y hy).2

end SingleControl.AppendixWall
