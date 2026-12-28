module
public import SingleControl.PulseNormal
public import SingleControl.PulseBackgroundWall

/-! # One common radius for convergent forces and prescribed background traces -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral.NormalProfile
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.WallData (Wall Extension)
open SingleControl.Cone.Rough (time)
open SingleControl.ImpulseGeneral.ExtensionBounds (Estimate jet)
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff Topology

variable {T M K : ℝ}

/-- Convergence of the body forces in time L² bounds every squared time integral. -/
theorem force_energy {Ω : Set Plane} {F : ℕ → Lp (H Ω) 2 (time T)}
    {F₀ : Lp (H Ω) 2 (time T)} (hF : Tendsto F atTop (𝓝 F₀)) :
    ∃ D : ℝ, ∀ n, (∫ t in Icc 0 T, ‖F n t‖^2) ≤ D := by
  obtain ⟨D,hD⟩ := (Metric.isBounded_range_of_tendsto _ hF).exists_norm_le
  refine ⟨D^2,fun n => ?_⟩
  simpa only [Lp.norm_sq_eq_integral_norm_sq] using
    pow_le_pow_left₀ (norm_nonneg (F n)) (hD (F n) ⟨n,rfl⟩) 2

variable {A Γ : Set Plane} {L : ℝ} {fr : Frame L} {dom : Domain (interior A) Γ}
  {c : Wall dom} {e : Extension c} {q : ℝ → ℝ} {s : Switched.Stream} {v : H1 (interior A)}
  {w g : ℕ → ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ}
  {F : ℕ → Lp (H (interior A)) 2 (time T)} {F₀ : Lp (H (interior A)) 2 (time T)}

/-- The threshold depends only on the fixed extension, the normal velocity,
the common trace bound and the convergent sequence of body forces. Any
larger radius can absorb the independent pulse and motion bounds. -/
theorem background_bounds (hK : Estimate (interior A) e.apply K)
    (hp : Function.Periodic q c.L) (d : Lift dom fr q s v)
    (hw : ∀ n, ContDiff ℝ ∞ (Function.uncurry (w n)))
    (hu : ∀ n t r, w n t r = u n t * q r)
    (hg : ∀ n, ContDiff ℝ ∞ (Function.uncurry (g n)))
    (hgp : ∀ n t, Function.Periodic (g n t) c.L)
    (hM : ∀ n, ∀ t ∈ Icc 0 T, ‖jet c (hw n) t‖ ≤ M)
    (hG : ∀ n, ∀ t ∈ Icc 0 T, ‖jet c (hg n) t‖ ≤ M)
    (hF : Tendsto F atTop (𝓝 F₀)) :
    ∃ R : ℝ, ∀ B ≥ R, 0 < B ∧ M ≤ B ∧ factor dom * K * M ≤ B ∧
      (∀ᵐ x ∂volume.restrict (interior A), ‖v.val 0 x‖ ≤ B) ∧
      ∀ n, (∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A),
          ‖(amplitude q (u n) t • v.val 0 : H (interior A)) x‖ ≤ B) ∧
        Nonempty (Ambient dom T B (amplitude q (u n)) (⇑(F n)) (ExtensionBounds.lift e (g n))) := by
  obtain ⟨C,_,hC⟩ := d.uniform_of_traces hp hw hu hM
  obtain ⟨D,hD⟩ := force_energy hF
  refine ⟨max 1 (max M (max (factor dom * K * M)
    (max (factor dom * (‖gradMap‖ * (K*M))) (max C D)))),fun B hB => ?_⟩
  simp only [max_le_iff] at hB
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hB
  have hb := zero_lt_one.trans_le h₁
  obtain ⟨hv,ha⟩ := hC B h₅
  refine ⟨hb,h₂,h₃,hv,fun n => ⟨(ha n).2,⟨?_⟩⟩⟩
  exact ExtensionBounds.ambient hK (hg n) (hgp n) hb.le
    (amplitude_smooth (hw n) (hu n)).continuous (ha n).1 (Lp.memLp (F n))
    ((hD n).trans h₆) (hG n) (by rwa [← mul_assoc]) h₄

end SingleControl.ImpulseGeneral.NormalProfile
