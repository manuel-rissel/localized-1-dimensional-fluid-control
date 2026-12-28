module
public import SingleControl.InjectDependEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of the nonlinear injection in data, force and amplitude -/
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


theorem trace_corrected (L : Lift Ω ψ) {a b : ℝ}
    (hu : LiftGraph u V (fun x => a*ψ x))
    (hv : LiftGraph v Dg (fun x => b*ψ x)) :
    DirichletGraph (u-v-(a-b) • L.q) (V-Dg-(a-b) • L.D) := by
  have hw := hv.add (L.trace.smul (a-b))
  rw [show (fun x => b*ψ x+(a-b)*ψ x) = (fun x => a*ψ x) by funext x; ring] at hw
  rw [sub_sub,sub_sub V]
  exact trace_difference hu hw

theorem Vorticity.difference (h : Vorticity dom S y J (fun t v => b t*ψ v) w Y)
    (hψ : ContDiff ℝ ∞ ψ) (hb : ContinuousOn b (Icc 0 S)) (hS : 0 < S)
    (hj : MemLp J 2 τ) :
    ∃ C > 0, ∀ {x : Scalar Ω} {F G : ℝ → H Ω} {a : ℝ → ℝ} {z : ℝ → Scalar Ω} {δ : ℝ},
      Vorticity dom S x F (fun t v => a t*ψ v) z G → MemLp F 2 τ →
      Amplitude S (a-b) (deriv (a-b)) → a S = b S →
      (∀ t ∈ Icc 0 S, |(a-b) t| ≤ δ ∧ |deriv (a-b) t| ≤ δ) → δ ≤ 1 →
      ‖z S-w S‖^2 ≤ C*(‖x-y‖^2 + δ^2 + 2*work S (F-J)) := by
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  obtain ⟨L,hq⟩ := fixed_lift dom hψ
  obtain ⟨B,hm⟩ := h.mixed hb hq
  let k (t) := 2 * coefficient dom L K (w t)
  have hk : IntegrableOn k (Icc 0 S) :=
    (coefficient_integrable dom L K hm h.continuous).const_mul 2
  have hn (t) : 0 ≤ k t := mul_nonneg (by norm_num) (coefficient_nonneg dom L l.nonneg _)
  refine ⟨Real.exp (∫ t in (0:ℝ)..S, k t),Real.exp_pos _,?_⟩
  intro x F G a z δ hz hf ha he hd hd'
  let e := a-b
  let p (t) := z t - w t - e t • L.q
  let D (t) := G t - Y t - e t • L.D
  let R (t) := total dom (z t) (G t) (F t) - total dom (w t) (Y t) (J t) -
    (-(deriv e t • L.V))
  have h' : ContinuousOn a (Icc 0 S) := by
    simpa only [sub_add_cancel] using ha.continuous.add hb
  obtain ⟨_,hm'⟩ := hz.mixed h' hq
  have hp : ContinuousOn p (Icc 0 S) :=
    (hz.continuous.sub h.continuous).sub (ha.continuous.smul continuousOn_const)
  have hv : MemLp (fun t => -(deriv e t • L.V)) 2 τ :=
    compact_mem (ha.slope.smul continuousOn_const).neg
  have hw : WeakFlux S p R :=
    (hz.equation.sub h.equation hz.flux h.flux).sub (L.flux ha) (hz.flux.sub h.flux) hv
  have hr : MemLp R 2 τ := (hz.flux.sub h.flux).sub hv
  have hg : MemLp D 2 τ := (hz.dissipation.sub h.dissipation).sub
    (compact_mem (ha.continuous.smul continuousOn_const))
  have hD : ∀ᵐ t ∂τ, DirichletGraph (p t) (D t) :=
    (hz.gradient.and h.gradient).mono (fun _ hh => trace_corrected L hh.1 hh.2)
  have h₀ : p 0 = x-y := by simp only [p,e,ha.start,hz.initial,h.initial,zero_smul,sub_zero]
  have h₁ : p S = z S-w S := by simp [p,e,he]
  rw [← h₁,← h₀]
  refine corrected_energy hS hp hw hr hg hD (hf.sub hj) hk hn ?_
  filter_upwards [hm'.fourth,hm.fourth,ae_restrict_mem measurableSet_Icc,hD]
    with t hu hv ht hG
  have h₂ := power_bound dom l hu hv hq (F t) (J t) (c := e t) hG (deriv e t)
  have h₃ := residual_bound dom l hv hq (hd t ht).1 (hd t ht).2 hd' (z t)
  unfold R
  rw [sub_neg_eq_add]
  apply h₂.trans
  change 2*(_ + _) ≤ (2 * coefficient dom L K (w t)) * (‖p t‖^2 + δ^2) + 2*‖F t-J t‖^2
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add h₃ le_rfl) (by norm_num)

end SingleControl.Injection
