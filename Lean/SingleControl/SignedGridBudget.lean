module
public import SingleControl.SignedGridSequence
public import SingleControl.ClockTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform physical amplitude bounds and the compensation cost -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}


theorem grid_preparation : ∃ b, Calibration.Preparation b := by
  obtain ⟨χ,N,hχ⟩ := grid_shape (τ := 1/4) (by norm_num)
  let b : ℝ → ℝ := fun x => χ (x-1/2)
  have hs : tsupport b ⊆ Ioo 0 1 := by
    intro x hx
    have hy : x - 1/2 ∈ Icc (-(1/4:ℝ)) (1/4) :=
      hχ.support (tsupport_comp_subset_preimage χ
        ((continuous_id : Continuous (id : ℝ → ℝ)).sub continuous_const) hx)
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact ⟨b,hχ.jet.smooth.comp (contDiff_id.sub contDiff_const),hs,fun _ _ => (hχ.range _).1,
    1/2,⟨by norm_num,by norm_num⟩,by unfold b; rw [hχ.unit _ (by norm_num)]; exact zero_lt_one⟩

theorem grid_budget {P : Type} [TopologicalSpace P] [CompactSpace P]
    {S : ℝ} {I : Set ℝ} {D : P → ℝ → ℝ}
    (hD : Cone.Background S S I D) :
    Continuous (fun z : P × ℝ => D z.1 z.2) ∧
    ∃ O > 0, ∀ k, ∀ t ∈ Icc 0 S, |D k t| ≤ O := by
  have hc : Continuous (fun z : P × ℝ => D z.1 z.2) := by simpa using hD.joint 0
  obtain ⟨O,ho⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := S))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨hc,max 1 O,zero_lt_one.trans_le (le_max_left _ _),fun k t ht => ?_⟩
  exact (ho (k,t) ⟨mem_univ _,ht⟩).trans (le_max_right _ _)

theorem grid_cost (a₀ b₁ α gain : ℝ) (b : ℝ → ℝ) :
    Tendsto (fun T => Clock.netCost a₀ b₁ ((α+1)*T*gain) (T^6*gain) b)
      (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [Clock.netCost] using
    ((((he.const_mul (α+1)).mul_const gain).add
      (((he.pow 6).mul_const gain).mul_const (Pulse.mass b))).const_mul (b₁-a₀))

end SingleControl.Signed
