module

public import Boundary.ReferenceVelocity

/-!
# A single cycle of the prescribed motion

The three displacements are constant off their own pulse intervals.
Their composition therefore follows the active field in each third
of the cycle, with zero velocity at the switching times.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.Pulse
open Spatial Set

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} (w : HarmonicLifts c)

def cycle (d θ : ℝ) (y : Plane) : Plane :=
  let X := w.first.extend w.mean.dom.bounded.closure
  let Y := (w.first.second w.mean.meanStream).extend w.mean.dom.bounded.closure
  X.Φ (-(d/5) * displacement Profiles.ρ (θ-2))
    (Y.Φ (-(d/5) * displacement Profiles.ρ (θ-1))
      (X.Φ (d * displacement Profiles.ρ θ) y))

omit spatialPair in
/-- A new pulse starts at time zero of its flow. Once it has advanced,
the input point is stationary. In either case the spatial contribution
to the derivative is just the derivative of that input. -/
private theorem step {ψ : Plane → ℝ} (X : Extension.Flow (closure Ω) ψ)
    {a : ℝ → ℝ} {p : ℝ → Plane} {t a' : ℝ} {p' : Plane}
    (ha : HasDerivAt a a' t) (hp : HasDerivAt p p' t) (h : a t = 0 ∨ p' = 0) :
    HasDerivAt (fun s => X.Φ (a s) (p s)) (a' • X.Z (X.Φ (a t) (p t)) + p') t := by
  let F (q : ℝ × Plane) := X.Φ q.1 q.2
  let D := fderiv ℝ F (a t,p t)
  have hF : HasFDerivAt F D (a t,p t) :=
    (X.joint.differentiable (by simp) _).hasFDerivAt
  have h₁ : D (a',0) = a' • X.Z (X.Φ (a t) (p t)) :=
    (hF.comp_hasDerivAt t (ha.prodMk (hasDerivAt_const t (p t)))).unique
      ((X.curve (p t) (a t)).scomp t ha)
  have h₂ : D (0,p') = p' := by
    rcases h with h | rfl
    · have ht := hF.comp_hasDerivAt t ((hasDerivAt_const t (a t)).prodMk hp)
      change HasDerivAt (fun s => X.Φ (a t) (p s)) (D (0,p')) t at ht
      simp only [h,X.identity] at ht
      exact ht.unique hp
    · exact map_zero D
  refine (hF.comp_hasDerivAt t (ha.prodMk hp)).congr_deriv ?_
  rw [show (a',p') = (a',(0:Plane)) + ((0:ℝ),p') by simp, map_add,h₁,h₂]

theorem cycle_deriv {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 0 < n)
    (j : ℕ) (t : ℝ) (y : Plane) :
    let X := w.first.extend w.mean.dom.bounded.closure
    let Y := (w.first.second w.mean.meanStream).extend w.mean.dom.bounded.closure
    let θ := cycleClock S S 1 n j
    let z := cycle w (S/n) (θ t) y
    HasDerivAt (fun r => cycle w (S/n) (θ r) y)
      (((15 * Profiles.ρ (θ t) - 3 * Profiles.ρ (θ t-2))/4) • X.Z z -
        (3 * Profiles.ρ (θ t-1)/4) • Y.Z z) t := by
  intro X Y θ z
  let d := S / n
  have hd : 0 < d := div_pos hS (Nat.cast_pos.mpr hn)
  have hθ : HasDerivAt θ (3/d) t := by
    apply (((((hasDerivAt_id' t).sub_const (S-1*S)).div_const (1*d)).sub_const
      (j:ℝ)).const_mul 3).congr_deriv
    simp [div_eq_mul_inv]
  let a (s : ℝ) := d * displacement Profiles.ρ (θ s)
  let b (i s : ℝ) := -(d/5) * displacement Profiles.ρ (θ s - i)
  have ha : HasDerivAt a (15 * Profiles.ρ (θ t) / 4) t := by
    apply (((displacement_derivative Profiles.ρ_smooth.continuous (θ t)).comp t hθ).const_mul
      d).congr_deriv
    field_simp
    ring
  have hb (i : ℝ) : HasDerivAt (b i) (-(3 * Profiles.ρ (θ t-i) / 4)) t := by
    apply (((displacement_derivative Profiles.ρ_smooth.continuous (θ t-i)).comp t
      (hθ.sub_const i)).const_mul (-(d/5))).congr_deriv
    field_simp
  let p (s : ℝ) := X.Φ (a s) y
  let q (s : ℝ) := Y.Φ (b 1 s) (p s)
  have hp : HasDerivAt p ((15 * Profiles.ρ (θ t) / 4) • X.Z (p t)) t :=
    (X.curve y (a t)).scomp t ha
  have hb₀ (i : ℝ) (hi : θ t ≤ i) : b i t = 0 := by
    unfold b
    rw [displacement_left Profiles.ρ_support.subset (sub_nonpos.mpr hi),mul_zero]
  have hq : HasDerivAt q (-(3 * Profiles.ρ (θ t-1) / 4) • Y.Z (q t) +
      (15 * Profiles.ρ (θ t) / 4) • X.Z (p t)) t := by
    apply step Y (hb 1) hp
    rcases le_total (θ t) 1 with h | h
    · exact Or.inl (hb₀ 1 h)
    · right
      simp [pulse_off _ (.inr h)]
  refine (step X (hb 2) hq ?_).congr_deriv ?_
  · rcases le_total (θ t) 2 with h | h
    · exact Or.inl (hb₀ 2 h)
    · right
      simp [pulse_off (θ t-1) (.inr (by linarith)),pulse_off (θ t) (.inr (by linarith))]
  · change -(3 * Profiles.ρ (θ t-2) / 4) • X.Z z +
      (-(3 * Profiles.ρ (θ t-1) / 4) • Y.Z (q t) +
        (15 * Profiles.ρ (θ t) / 4) • X.Z (p t)) = _
    have hz : z = X.Φ (b 2 t) (q t) := rfl
    rcases le_total (θ t) 2 with h | h
    · rw [hz,hb₀ 2 h,X.identity,pulse_off (θ t-2) (.inl (sub_nonpos.mpr h))]
      rcases le_total (θ t) 1 with h' | h'
      · rw [show q t = p t by unfold q; rw [hb₀ 1 h', Y.identity]]
        simp [neg_smul,sub_eq_add_neg,add_comm]
      · simp [pulse_off _ (.inr h'),neg_smul]
    · simp [pulse_off (θ t-1) (.inr (by linarith)),pulse_off (θ t) (.inr (by linarith)),
        neg_div]

end LocalizedBoundary.Pulse
