module
public import SingleControl.ImpulseGeneralSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A weak wall limit vanishes on the common free tail -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
open SingleControl.Cone.Passive (cut cut_ae)

section
variable {T b : ℝ}

private theorem supported_pair {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (x y : Lp D 2 (time T))
    (h : ∀ᵐ t ∂time T, t ∈ Ioc b T → y t = 0) : ⟪cut b T x,y⟫_ℝ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [cut_ae b T x,h] with t ht he
  rw [ht,Pi.zero_apply]
  by_cases hm : t ∈ Ioc b T
  · rw [he hm,inner_zero_right]
  · rw [indicator_of_notMem hm,inner_zero_left]

private theorem supported_limit {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {x : Lp D 2 (time T)} {y : ℕ → Lp D 2 (time T)} (hb : 0 ≤ b)
    (h : ∀ n, ∀ᵐ t ∂time T, t ∈ Ioc b T → y n t = 0)
    (hw : ∀ H : Lp D 2 (time T) →L[ℝ] ℝ, Tendsto (fun n => H (y n)) atTop (𝓝 (H x))) :
    ∀ᵐ t ∂volume.restrict (Icc b T), x t = 0 := by
  have he : ⟪cut b T x,x⟫_ℝ = 0 := by
    have hv : Tendsto (fun n => ⟪cut b T x,y n⟫_ℝ) atTop (𝓝 0) := by
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (supported_pair x _ (h n)).symm)
    exact tendsto_nhds_unique (hw (innerSL ℝ (cut b T x))) hv
  have hz : cut b T x = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
    refine Eq.trans ?_ he
    rw [L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cut_ae b T x] with t ht
    rw [ht]
    by_cases hm : t ∈ Ioc b T <;> simp [hm]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hs : Ioc b T ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hb)
  have h₁ := cut_ae b T x
  rw [hz] at h₁
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset hs h₁,
    ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_zero D 2 (time T))] with t ht hu hv
  rw [indicator_of_mem ht] at hu
  exact hu.symm.trans hv

end

variable {A Γ : Set Plane} {B J K T γ : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {Z : Correction J T}
variable {η : Type} [Fintype η]
variable {b : ℝ} {F : Load (interior A) T}
  {x : H (interior A)} {g : Lp (H (interior A)) 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
  {Z₀ : ℝ → H (interior A)}

theorem Sequence.trace_off (a : Sequence f r η b x F Z Z₀ g) (hb : 0 ≤ b)
    (hs : ∀ n i, ((a.cell n).J i).stop ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc b T), Z t = 0 := by
  refine supported_limit hb ?_ a.weak
  intro n
  filter_upwards [a.step n] with t ht
  intro hu
  rw [ht]
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
    (fun m : t ∈ (a.cell n).interval i => hu.1.not_ge (m.2.trans (hs n i))) _

end SingleControl.ImpulseGeneral
