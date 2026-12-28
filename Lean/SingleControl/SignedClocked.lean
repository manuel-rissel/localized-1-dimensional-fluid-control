module
public import SingleControl.ClockAttempts
public import SingleControl.CalibrationClocked

/-! # Realizing the finite clocked experiments from the measured mesh -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Topology

theorem clocked (build : Clock.Attempts) : Calibration.Clocked := by
  intro A E Γ dom c p L δ R t u τ f B₀ I U F q e j ψ tube v₀ a band b prep m K α b₀
    M N gain lo hi B J O plan S η ε H l _ hη hε K₀ P _ _ _ _ _ _ X drive A₀ D I₀ J₀
    a₀ a₁ s hA _ hD hO hD' ha h₁ hb hs hi W G T D₀ hT hD₀ hc U₀ hU
  have hoff (k : P) (t : ℝ) (ht : s ≤ t) : A₀ k t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hv =>
      (hb.le.trans ht).not_gt (hi (Or.inl (hA.common k hv))).2)
  exact build l X drive W G plan hD₀ hT hη hε ha h₁ hb hs hA hD hO hD' hoff hU hc

/-- A common finite clocked family for every sufficiently fine mesh,
with the actual vorticity estimates and the prescribed primitive budget. -/
theorem physical_clock : Calibration.Clocked := clocked Clock.attempts

end SingleControl.Signed
