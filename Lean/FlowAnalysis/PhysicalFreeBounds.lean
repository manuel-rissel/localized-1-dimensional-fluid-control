module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.SmoothFreeEvolution
public import FlowAnalysis.DirectActuatorPulse

@[expose] public section

/-!
# Uniform short-time high bounds for actual physical free curves

The bound is derived from the genuine free equation and the initial high
norm. It is uniform over all initial fields with that norm bound and uses
the already proved zero-forcing specialization of the physical energy
estimate. No bound on the unknown evolving solution is assumed.
-/

noncomputable section

namespace FlowAnalysis.PhysicalFreeBounds

open Set RealSmoothSobolev TorusSobolev PhysicalStress DirectActuatorPulse

theorem realize_norm_mono {m n : ℕ} (hmn : m ≤ n) (u : SmoothField) :
    ‖realize m u‖ ≤ ‖realize n u‖ :=
  SobolevScale.norm_ofSmoothVector_mono hmn
    (SobolevLens.ofPeriodicPlanar u (smooth u) (periodic u))

/-- A uniform initial high-norm bound supplies one common positive time
threshold and one common high bound for the actual free physical curves. -/
theorem high_norm_le {ν : ℝ} (D : SmoothFreeEvolution.Data ν)
    (n : ℕ) (hn : 4 ≤ n) (hν : 0 ≤ ν) {M Δ : ℝ} (hM : 0 ≤ M)
    (hΔ : 0 < Δ) (hsmall : Δ ≤ threshold n (0 : SmoothField) M)
    (v : SmoothField) (hv : ∀ p, divergence (v : ℝ × ℝ → ℝ × ℝ) p = 0)
    (hstart : ‖realize n v‖ ≤ M) :
    ∀ s ∈ Icc (0 : ℝ) Δ,
      ‖realize n (D.curve v s)‖ ≤ highBound n (0 : SmoothField) M := by
  have h := DirectActuatorPulse.high_norm_le n hn (D.curve v)
    (fun s => SmoothFreeEvolution.rhs n ν (D.curve v s)) (0 : SmoothField)
    hΔ hν hM hsmall (D.divergence v hv)
    (fun s hs => D.hasDerivAt v hv n s hs.1)
    (by simpa only [D.initial] using hstart) ?_
  · intro s hs
    have hr : s / Δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hΔ.le, (div_le_one hΔ).mpr hs.2⟩
    have heq : Δ * (s / Δ) = s := by field_simp
    simpa only [rescaled, heq] using h (s / Δ) hr
  · intro s _
    unfold SmoothFreeEvolution.rhs projected
    simp only [map_zero, smul_zero]
    module

end FlowAnalysis.PhysicalFreeBounds
