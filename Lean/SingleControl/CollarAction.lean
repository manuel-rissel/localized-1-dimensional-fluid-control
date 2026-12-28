module

public import SingleControl.CollarMajor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Admissible nonnegative harmonic flows and the physical correction bound
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word

variable {L R δ : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {l : Leg U}

/-- One physical elementary motion. Signs and durations have already
been encoded in a nonnegative level multiplier. -/
structure Action (w : Wall L U) (f : Frame L) (Ω : Set Plane) where
  coeff : Slow U
  nn : ∀ t, 0 ≤ coeff t
  g : Switched.Stream
  harmonic : g.Harmonic Ω
  trace : ∀ s, g.ψ (f.point s) = -(w.q s)^2 * w.φ s * coeff (w.q s)
  flow : Extension.Flow (closure Ω) g.ψ

theorem Wall.lift (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ) (a : Slow U) :
    ∃ g : Switched.Stream, g.Harmonic Ω ∧ ∀ s,
      g.ψ (f.point s) = -(w.q s)^2 * w.φ s * a (w.q s) := by
  apply b.harmonic_lift dom
  · intro s
    simp only [w.repeat_q s,w.repeat_φ s]
  exact ((w.smooth_q.pow 2).neg.mul w.smooth_φ).mul (a.smooth.comp w.smooth_q)

theorem Wall.action (w : Wall L U) (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (a : Slow U) (ha : ∀ x, 0 ≤ a x) : ∃ A : Action w f Ω, A.coeff = a := by
  obtain ⟨g,hg,hw⟩ := w.lift b dom a
  obtain ⟨g'⟩ := Extension.exists_extension b.tube.compact.isBounded g.ψ g.smooth
  exact ⟨⟨a,ha,g,hg,hw,g'⟩,rfl⟩

theorem scaled_harmonic {g : Switched.Stream} (hg : g.Harmonic Ω) (r : ℝ) (x : Plane)
    (hx : x ∈ Ω) : laplace (r • g.ψ) x = 0 := by
  have h := linear_laplace r g.smooth (contDiff_const (c := (0:ℝ))) x
  have he : laplace g.ψ x = 0 := hg x hx
  rw [he] at h
  rw [show (fun _ : Plane => (0:ℝ)) = (0 : Plane → ℝ) from rfl,sub_zero] at h
  simpa [laplace,Hess] using h

theorem scaled_velocity (g : Switched.Stream) (r : ℝ) (x : Plane) :
    velocity (r • g.ψ) x = r • velocity g.ψ x := by
  have h := linear_velocity r g.smooth (contDiff_const (c := (0:ℝ))) x
  rw [show (fun _ : Plane => (0:ℝ)) = (0 : Plane → ℝ) from rfl,sub_zero] at h
  simpa [velocity,rotate] using h

theorem major_correction (b : Band f Ω E δ R) (dom : Domain Ω Γ)
    (z : Scale L) (χ : Cut R) (ha : w.Matches z (tsupport l.a.toFun)) (m : Major l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ A : Action w f Ω, A.coeff = m.coeff h →
      ∀ x ∈ Ω, ‖A.flow.Z x - Extension.field ((w.packet z χ l ha).physical f h) x‖ ≤ M*h^2 := by
  let p := w.packet z χ l ha
  obtain ⟨C,hC,hc⟩ := p.correction b
  obtain ⟨g,hg,hw⟩ := w.lift b dom m.fixed
  obtain ⟨D,hd⟩ := b.tube.compact.exists_bound_of_continuousOn
    (Extension.field_smooth g.smooth).continuous.continuousOn
  refine ⟨C + |D|,by positivity,?_⟩
  filter_upwards [hc] with h hh
  intro A hA x hx
  have hs : ContDiff ℝ ∞ ((h^2) • g.ψ) := (contDiff_const (c := h^2)).smul g.smooth
  let k : Switched.Stream := ⟨A.g.ψ - (h^2) • g.ψ,A.g.smooth.sub hs⟩
  have hk : k.Harmonic Ω := by
    intro y hy
    have he := linear_laplace 1 A.g.smooth hs y
    have hu : laplace A.g.ψ y = 0 := A.harmonic y hy
    rw [one_smul,hu,scaled_harmonic hg _ y hy,sub_zero,mul_zero] at he
    exact he
  have ht (s : ℝ) : k.ψ (f.point s) = h^2 * p.S s * p.X (p.Q s/h) := by
    simp only [k,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,A.trace,hw,hA,p,Wall.packet,Profile.X]
    linear_combination -w.φ s * m.identity h (w.q s)
  have he := hh k hk ht x hx
  have hv := linear_velocity 1 A.g.smooth hs x
  rw [one_smul,one_smul,scaled_velocity] at hv
  have hv' : Extension.field k.ψ x =
      Extension.field A.g.ψ x - h^2 • Extension.field g.ψ x := hv
  rw [hv'] at he
  rw [A.flow.agree x (subset_closure hx),add_mul]
  let q := Extension.field (p.physical f h) x
  have h₁ : Extension.field A.g.ψ x - q =
      (Extension.field A.g.ψ x - h^2 • Extension.field g.ψ x - q) + h^2 • Extension.field g.ψ x :=
    by abel
  apply le_trans (congrArg norm h₁).le
  refine (norm_add_le _ _).trans (add_le_add he ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((hd x (subset_closure hx)).trans (le_abs_self _)) (sq_nonneg _)

end SingleControl.CollarWave
