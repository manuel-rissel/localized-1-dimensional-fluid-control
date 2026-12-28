module
public import SingleControl.Theorems.ConstantSources
import Mathlib.Tactic.Linarith

/-! # Keeping the projected sources inside the supplied periodic disk -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.StationarySupport
open Set FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalObservations (strong)
open TorusSobolev (Sobolev)
open LocalTorusForcing (toTorus)
open SmoothCurlSeparation (lifted realize_mem_lifted closed_lifted preserves_lifted)
open AdjointScalar (scalars velocity)
open SingleControl.Counting
attribute [local irreducible] TorusSobolev.HasOrder

variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {z : ℝ × ℝ} {r : ℝ}

open ForcedGeometry

/-- The stationary rule and the given disk supply a smaller open patch
of local mean-free sources. The inclusion retains the original centre. -/
theorem sources_in (h : Stationary.Periodic.Mix m A) (hm : m ≤ 1)
    (hA : A ≤ (strong m).topologicalClosure) (hc : IsClosed (A : Set (Sobolev (m:ℝ))))
    (hp : 0 < r) (hlocal : ∀ u : SmoothField, u ∈ solenoidalFields →
      supportedIn u (toTorus '' disk z r) → realize m (B u) ∈ A) :
    ∃ O, IsOpen O ∧ toTorus z ∈ O ∧ O ⊆ toTorus '' disk z r ∧
      SmoothFamily.LocalForcingAvailable 1 (lifted A hm) O := by
  have hi := h.lift_mixed hm hA hc
  have hr : Rules (m := 1) (lifted A hm) := by
    refine ⟨closed_lifted hc hm,?_,?_⟩
    · intro u v hu hv h0 _ ha hb
      exact hi u v hu hv (h0.symm ▸ (lifted A hm).zero_mem) ha hb
    intro u W hu h0 _ ha hb
    exact preserves_lifted (h.preserves hA) hm u W hu ((h0 1).symm ▸ (lifted A hm).zero_mem) ha hb
  obtain ⟨a,ha,hs,hsub⟩ := nested z hp
  have hpairs : ScalarForcing.LensPairs (m := 1) (pull z (lifted A hm)) ha :=
    pairs ha fun u hu hu' => (realize_mem_lifted hm _).mpr (hlocal u hu (hu'.trans hsub))
  have hloc := ScalarForcing.local_forcing_of_pairs (hr.pullback z) (hi.pullback z) ha hs hpairs
  let V := toTorus '' ScalarForcing.Disk.region a
  have ho : IsOpen V :=
    PeriodicFlowTorus.toTorus_isOpenQuotientMap.isOpenMap _ (ScalarForcing.Disk.isOpen_region a)
  have hv : V ⊆ Profiles.region a := by
    apply image_mono
    intro x hx
    change ‖RotationPlane.E x‖ < a/200 at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [RotationPlane.norm_E x,hx,ha]
  refine ⟨(fun x => x - toTorus z) ⁻¹' V,ho.preimage (continuous_id.sub continuous_const),
    ?_,(preimage_mono hv).trans hsub,translated_local z hloc⟩
  exact ⟨0,ScalarForcing.Disk.zero_mem ha,by
    change toTorus 0 = toTorus z - toTorus z
    rw [← TorusConvolution.toTorus_sub,sub_self]⟩

end SingleControl.Theorems.StationarySupport
