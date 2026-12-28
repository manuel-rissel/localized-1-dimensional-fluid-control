module

public import SingleControl.CollarClockError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An error tending to zero uniformly in all time signals and slot choices
-/

@[expose] public noncomputable section
namespace SingleControl.Clock
open MeasureTheory Pulse Cone.Rough
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000


variable {T a b h ρ R d M : ℝ} {n : ℕ}
  {σ : Fin n → Pulse.Slot} {f : ℝ → ℝ} {I : Set ℝ}
  {K : Type} [TopologicalSpace K] {A : K → ℝ → ℝ}
  {U : K → Lp ℝ 2 (time T)}

theorem level_limit [CompactSpace K] (a b R d : ℝ)
    (ha : Cone.Background T T I A)
    (hu : ∀ k, ⇑(U k) =ᵐ[time T] A k + d • refund a) :
    ∃ err : ℝ → ℝ, Tendsto err (𝓝[>] 0) (𝓝 0) ∧
      ∀ {h : ℝ} {n : ℕ} {σ : Fin n → Pulse.Slot}, Timing T a b h (R*h) σ →
        ∀ k (u : Lp ℝ 2 (time T)), ⇑u =ᵐ[time T] level T a (R*h) d σ (A k) →
          ‖u-U k‖ ≤ err h := by
  have hc : Continuous (fun z : K × ℝ => A z.1 z.2) := by simpa using ha.joint 0
  have hk : IsCompact ((univ : Set K) ×ˢ Icc (0:ℝ) T) := isCompact_univ.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hf : MemLp (refund a) 2 (time T) := (refund_smooth a).continuous.continuousOn
    |>.memLp_of_subset_isCompact isCompact_Icc measurableSet_Icc (Subset.refl _)
  let z := hf.toLp _
  let w := fun h : ℝ => (b-a)*4*R^2*h
  refine ⟨fun h => Real.sqrt (w h*|M|^2) + w h*|M| * ‖z‖,?_,?_⟩
  · have hw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h.const_mul ((b-a)*4*R^2)
    simpa only [zero_mul,Real.sqrt_zero,zero_add] using ((hw.mul_const (|M|^2)).sqrt.add ((hw.mul_const |M|).mul_const ‖z‖))
  intro h n σ m k u he
  have hm : w h = n*(4*(R*h)^2) := by unfold w; rw [← m.width]; ring
  simp only [hm]
  exact m.level_error (ha.valid k).smooth.continuous (abs_nonneg _)
    (fun t ht => (hM (k,t) ⟨mem_univ _,ht⟩).trans (le_abs_self _))
    he (hu k) hf.coeFn_toLp

end SingleControl.Clock
