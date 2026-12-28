module
public import SingleControl.InjectLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short injection from a fixed wall profile at several ages -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


/-- The amplitudes and heat packets are chosen before the individual
forcing and incoming scalar. The primitive bound is independent of the
coefficient vector on the specified ball. -/
theorem packet_injection (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hs : ∀ j, tsupport (b j) ⊆ Ioo 0 1)
    (hd : 0 < d) (hc : IsCompact D) (A : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, r^2 < d ∧
      ∃ (u : Plane → ℝ) (P : Fin n → ℝ → Scalar Ω) (Y : Fin n → ℝ → H Ω),
      EqOn u ψ (frontier Ω) ∧
      (∀ j, WallPath 1 (r^2) 0 (P j) (Y j) (fun t x => signal r (b j) t*u x)) ∧
      (∀ j, P j 0 = 0) ∧
      ∀ c : Fin n → ℝ, ‖c‖ ≤ A →
        ContDiff ℝ ∞ (signal r (train b c)) ∧
        tsupport (signal r (train b c)) ⊆ Ioo 0 (r^2) ∧
        (∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, signal r (train b c) s| ≤ B*r) ∧
        ∀ {x : Scalar Ω}, ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
        ∃ z H, Vorticity dom (r^2) x (fun t => F (d-r^2+t))
          (fun t x => signal r (train b c) t*u x) z H ∧
          ∀ t ∈ Icc 0 (r^2), ‖z t - ∑ j, c j • P j t‖ < ε := by
  obtain ⟨K,hK,hl⟩ := scaled_lifts dom hψ
  obtain ⟨B,hB,hp⟩ := train_pulses hb hs A
  refine ⟨B,hB,?_⟩
  filter_upwards [hl,scaled_injection dom hK hB hψ hd hc he,self_mem_nhdsWithin]
    with r hr ht hr'
  have hr₀ : 0 < r := hr'
  obtain ⟨u,hu,L,hL⟩ := hr
  obtain ⟨P,Y,hP,h₀⟩ := packet_family dom hr₀ hL hb hs
  refine ⟨ht.1,u,P,Y,hu,hP,h₀,?_⟩
  intro c hA
  have ha := hp r hr₀ c hA
  refine ⟨signal_smooth (train_smooth hb c) _,signal_support hr₀ (train_support hs c),
    fun _ h => ha.primitive hr₀ h,?_⟩
  obtain ⟨Q,G,hQ,hq,h⟩ := ht.2 hu hL ha
  intro x hx F hf
  obtain ⟨z,H,hz,hz'⟩ := h hx F hf
  refine ⟨z,H,hz,fun t ht' => ?_⟩
  have hi : Q 0 = (∑ j, c j • P j) 0 := by simp [hq,Finset.sum_apply,h₀]
  have hh := same_heat dom hQ (wall_train dom r c hP) hi ht'
  simpa only [hh,Finset.sum_apply,Pi.smul_apply] using hz' t ht'

end SingleControl.Injection
