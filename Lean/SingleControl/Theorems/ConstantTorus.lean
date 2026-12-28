module
public import SingleControl.StationaryTorus
public import SingleControl.Theorems.CountingPeriodicRank

/-! # The stationary interaction rule on the torus -/

@[expose] public noncomputable section
namespace SingleControl.Stationary.Periodic
open Set Filter FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted preserves_lifted)
open ControlFoundations.AdjointEvolution
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {k : Energy.Forcing}

/-- For a constant trajectory only the forward inclusion is needed. -/
def Mix (m : ℕ) (A : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ u : SmoothField, u ∈ solenoidalFields → realize m u ∈ A → realize m (B u) ∈ A →
    ∀ S : ℝ, 0 < S → ∀ x y, x ∈ A → (x,y) ∈ Energy.Torus.Graph m (fun _ => u) 0 S → y ∈ A

theorem mix_of_stable (hA : A ≤ (strong m).topologicalClosure)
    (h : Energy.Torus.Stable m k A) : Mix m A := by
  intro u hu he hb S hs x y hx hg
  exact h _ hs _ _ (path hu (mean hA he) k S) he he (fun _ _ => hb) _
    (left_mem_Icc.mpr hs.le) _ _ hg hx

/-- Invariance along smooth solutions of the autonomous equation. -/
theorem Mix.preserves (h : Mix m A) (hA : A ≤ (strong m).topologicalClosure) :
    AdjointStable.Preserves m A := by
  intro u W hu hb he hv hw hd hz
  rw [← realize_B] at hb
  exact h u hu he hb 1 zero_lt_one _ _ hv
    (subset_closure ⟨W,⟨hw,hd⟩,mean hA hv,hz,rfl⟩)

/-- Difference quotients give the second clause of the interaction rule
from forward propagation alone. -/
theorem Mix.interact (h : Mix m A) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) :
    ScalarForcing.MixedClosure (m := m) A := by
  intro u v hu hv hb he hz
  rw [← realize_B] at hb
  have hd := S_hasDerivAt u hu v hv m 0 (left_mem_Icc.mpr zero_le_one)
  rw [S_initial u hu v hv] at hd
  rw [← neg_mem_iff]
  apply hc.mem_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simp only [zero_add]
  apply A.smul_mem
  apply A.sub_mem
  · apply h u hu he hb t ht.1 _ _ (show realize m (S u hu v 0) ∈ A by
      rwa [S_initial u hu v hv])
    apply subset_closure
    refine ⟨S u hu v,⟨fun s _ => S_solenoidal u hu v s,
      fun n s hs => S_hasDerivAt u hu v hv n s (Icc_subset_Icc_right ht.2 hs)⟩,?_,?_,rfl⟩
    · rw [S_initial u hu v hv]
      exact mean hA hz
    rw [S_mean]
    exact mean hA hz
  rwa [S_initial u hu v hv]

/-- The mixed interaction remains available after pulling back to order one. -/
theorem Mix.lift_mixed (h : Mix m A) (hm : m ≤ 1) (hA : A ≤ (strong m).topologicalClosure)
    (hc : IsClosed (A : Set (Sobolev (m:ℝ)))) :
    ScalarForcing.MixedClosure (m := 1) (lifted A hm) := by
  intro u v hu hv hb he hz
  rw [← realize_B,realize_mem_lifted,realize_B] at hb
  rw [realize_mem_lifted] at he hz
  rw [← LinearizedVorticityOperator.realize_mixed,realize_mem_lifted,
    LinearizedVorticityOperator.realize_mixed]
  exact h.interact hA hc _ _ hu hv hb he hz

end SingleControl.Stationary.Periodic
