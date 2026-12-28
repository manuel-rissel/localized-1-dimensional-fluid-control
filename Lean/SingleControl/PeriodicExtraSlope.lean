module
public import SingleControl.PeriodicExtraSlopeBound

/-! # The physical derivative inequality for limiting weak solutions

Use the time primitive and the strong L² limit of derivatives to retain
the viscosity and force coefficients at the physical period. The velocity
in the lower Sobolev space has the stated value at every time.
-/

@[expose] public noncomputable section
namespace SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget)
open Planar.Extras.TorusData Planar.PeriodicData
open SingleControl.PeriodicQuantitative
open SingleControl.TorusEvolution (Path)
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {ν T b : ℝ} {x : L2} {f u : ℝ → L2} {y : ℝ → WeakTorus.V1}

/-- For m ≥ 2, the same upper bound as in the Galerkin estimate holds
almost everywhere for the weak solution itself. A positive delay permits
arbitrary energy data. No time-derivative or energy-balance hypothesis is
made on that solution. -/
theorem derivative (m : ℕ) (hm : 2 ≤ m) (hν : 0 < ν) (hT : 0 < T) (hb : b ∈ Icc 0 T)
    (hx : 0 < b ∨ MemHs m x) (hf : MemL2Hs (m-1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (hu : PeriodicBalance.Equation ν T x f u y) :
    StrongOn m b T u ∧ ∃ (A : ℝ → H (m-1)) (D : Path (H (m-1)) b T),
      (∀ t ∈ Icc b T, forget (m-1) (A t) = u t) ∧
      ∀ᵐ t ∂volume.restrict (Icc b T), HasDerivAt A (D t) t ∧
        HasDerivAt u (forget (m-1) (D t)) t ∧
        hsNorm (m-1) (forget (m-1) (D t)) ≤
          ν * hsNorm (m+1) (u t) + hsNorm (m-1) (f t) +
          (4 * constant m) * hsNorm 2 (u t) * hsNorm m (u t) := by
  obtain ⟨k,hk,hx'⟩ : ∃ k, (0 < b ∨ k = m) ∧ MemHs k x := by
    rcases hx with hp | hp
    · exact ⟨0,.inl hp,SobolevNorm.memHs_zero x⟩
    · exact ⟨m,.inr rfl,hp⟩
  have h₀ : Velocity x := hu.initial ▸ hu.solenoidal 0 (left_mem_Icc.mpr hT.le)
  have hsol := hu.solution hT (EnergyApproximation.memLp_data hf)
  obtain ⟨w,hw⟩ := approximate hν hT hb hk hx' ⟨h₀,hf,hr⟩ hsol
  cases m with
  | zero => omega
  | succ j =>
    obtain ⟨D,E,hE,hD⟩ := slope_limit hm hν hT hb hk hsol hw
    obtain ⟨A,hA,hA'⟩ := slope_curve hm hν.le hb hw hE hD
    refine ⟨hw.strong,A,D,hA,?_⟩
    have hi : ∀ᵐ t ∂volume.restrict (Icc b T), t ∈ Ioo b T := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi,hA',slope_bound hm hν.le hb.1 hw hE hD] with t ht hd he
    refine ⟨hd,?_,he⟩
    apply ((forget j).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hA s (Ioo_subset_Icc_self hs)).symm

end SingleControl.PeriodicExtra
