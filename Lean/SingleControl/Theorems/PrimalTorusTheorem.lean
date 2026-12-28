module
public import SingleControl.Theorems.PrimalTorusChart
public import SingleControl.Theorems.PrimalTorusMatching
public import SingleControl.PeriodicExtraProfile
public import SingleControl.PeriodicDomain

/-! # Periodic matching from the overlap calculation and short-time transport -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.PrimalTorus
open SingleControl.PeriodicExtra
open Set Filter MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (H forget variations)
open ControlFoundations.WeakGluing (join join_terminal)
open Planar.Periodic (V)
open Planar.TorusCriterion (wrap wrap_sol wrap_mean)
open SingleControl.Periodic (StrongSolution strong_solution controlled_mean)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {r k : ℕ} {ν T b ε : ℝ} {x : L2} {f : ℝ → L2}
  {e : ℂ ≃ₗᵢ[ℝ] ℂ} {W : C(Torus, Plane)} {z : Plane} {a : ℝ}

theorem full_interval (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hT : 0 < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo 0 T ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          G y = G v := by
  have hb := div_pos ha period_pos
  have h := chart_support e (period⁻¹ • z) hb
  have hsame := hw.unique (physical e ha hi).formula
  obtain ⟨α,hα,u,hu,hy⟩ := match_family (g := fun _ : Unit => wrap h)
    (fun _ => wrap_sol h) (fun _ => wrap_mean h)
    (saturates e hb (Periodic.flat_of_chart ha hi)) hν hT hx hf hr v hv hU G hG hs hε
  have he : Planar.FiniteControls.total f
      (fun _ : Unit => PhysicalObservations.representativeField (wrap h)) α =
      (fun t => f t + α () t • toL2 W) := by
    funext t
    rw [hsame]
    simp [Planar.FiniteControls.total,field]
  rw [he] at hu
  obtain ⟨hα,hk,ht⟩ := hα ()
  exact ⟨α (),hα,hk,ht,u,hu,hy⟩

theorem in_window (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hx : Velocity x)
    (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + α t • toL2 W) u ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          G y = G v := by
  rcases hb.eq_or_lt with h | hb
  · subst b
    obtain ⟨α,hα,hk,ht,u,hu,hy⟩ :=
      full_interval ha hi hw hν hT hx hf hr v hv hU G hG hs hε
    exact ⟨α,hα,hk,ht,u,hu,hy⟩
  obtain ⟨δ,hδ,rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ T = b + δ :=
    ⟨T-b,sub_pos.mpr hT,(add_sub_cancel _ _).symm⟩
  have hfb : MemL2Hs (max 1 r - 1) b f := by
    simpa only [zero_add] using
      (ForceCost.shift_mem hf (a := 0) (d := b) le_rfl (by simpa using hT.le))
  have hrb : ∀ᵐ t ∂volume.restrict (Icc 0 b), IsReal (f t) :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.le) hr
  obtain ⟨u,hu⟩ := Planar.Periodic.energy_existence hν hb hx hfb hrb
  have htail : ∀ᵐ t ∂volume.restrict (Icc 0 δ), IsReal (f (b+t)) := by
    have hμ := Measure.restrict_mono_set (volume : Measure ℝ)
      (show Icc b (b+δ) ⊆ Icc 0 (b+δ) from Icc_subset_Icc_left hb.le)
    exact (ForceCost.translate b δ).quasiMeasurePreserving.ae
      (hr.filter_mono (ae_mono hμ))
  have hmean : mean (forget r v.val) = mean (u b) +
      (∫ t in (0:ℝ)..δ, mean (f (b+t))) := by
    have hint := ForcedMean.integrable_mean hf
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mpr
      (hint.mono_set (Icc_subset_Icc_right hT.le))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (hint.mono_set (Icc_subset_Icc_left hb.le))
    rw [hv, Planar.Periodic.energy_mean hb hx hfb hrb hu,
      intervalIntegral.integral_comp_add_left (fun t => mean (f t)) b, add_zero,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  obtain ⟨α,hα,hk,ht,u₁,hu₁,y,hy,hyU,he,hF⟩ :=
    full_interval ha hi hw hν hδ (hu.solenoidal b (right_mem_Icc.mpr hb.le))
      (ForceCost.shift_mem hf hb.le le_rfl) htail v hmean hU G hG hs hε
  obtain ⟨β,hβ,hβ',hsup,hjoin⟩ := Planar.Periodic.join_scalar hb hδ hu W hα hk ht hu₁
  refine ⟨β,hβ,hβ',hsup,join b u u₁,hjoin,y,?_,hyU,?_,hF⟩
  · rw [join_terminal b δ hδ,hy]
  · rw [join_terminal b δ hδ]
    exact he

/-- The local nonlinear version of Theorem 2.3 in a prescribed final interval.
Only increments of zero mean need to give all observation directions.
The observation has no regularity requirement outside its neighbourhood. -/
theorem theorem_2_3 (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    (hx : Velocity x) (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (G : V r → Fin k → ℝ) (hG : ContDiffOn ℝ 1 G U)
    (hs : ∀ y : Fin k → ℝ, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = y) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          G y = G v := by
  obtain ⟨α,hα,hk,ht,u,hu,hy⟩ := in_window ha hi hw hν hb hT hx hf hr v hv hU G hG hs hε
  have hW := hw.physical ha hi
  exact ⟨α,hα,hk,ht,u,strong_solution hν (hb.trans_lt hT) hf hr hW.smooth hα.continuous hu,
    controlled_mean hx hf hr hW.invisible.1 hu,hy⟩

end SingleControl.Theorems.PrimalTorus
