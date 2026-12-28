module
public import SingleControl.ImpulseGeneralBackground
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Passing final-interval support to limits of loads and drifts -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Cone.Rough
open SingleControl.Calibration (Cut Grid derivative integrated signedSamples fresh shifted)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T t γ δ β : ℝ} {f : Frame J}
  {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : ℕ → Load (interior A) T}
  {P : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
  {q : ∀ n, Cut dom T T γ (h n) β C (p n) l (G n) (P n)}

open SingleControl.AppendixWall (Correction correction correction_ae WeakLoad)
open SingleControl.Calibration (Wall wallLoad wallLoad_test)
variable {Z : Correction J T} {Z' : ℕ → Correction J T}
   {c : ∀ n, Cells T (h n) (p n)} {d : ∀ n, κ n → Wall J}

variable {η : Type} [Fintype η] {M : Fields (interior A) η}
    {U : Scalar (interior A) →L[ℝ] H (interior A)}
    {w : ∀ n, η → κ n × Fin m → ℝ}
    {H₁ H₂ : ℕ → ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    {P' : ℕ → V (interior A) T →L[ℝ] Load (interior A) T}
variable {b W : ℝ} {F : Load (interior A) T}
    {x : H (interior A)} {v : V (interior A) T →L[ℝ] Load (interior A) T}
    {g : Lp (H (interior A)) 2 (time T)}
    {g' : ℕ → Lp (H (interior A)) 2 (time T)} {e : ℕ → Lp ℝ 2 (time T)}
variable {r : ∀ n, Raw dom Y V₀ T γ (h n) B (p n) l (G n) (P n)}
    {Z₀ : ℝ → H (interior A)}
variable {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    {tube : Tube f A E δ}


theorem body_limit {G : ℕ → Load Ω T} {F : Load Ω T}
    {g : Lp (H Ω) 2 (time T)} {g' : ℕ → Lp (H Ω) 2 (time T)} (hb : 0 ≤ b)
    (hF : Tendsto G atTop (𝓝 F)) (hg : Tendsto g' atTop (𝓝 g))
    (ha : ∀ n, BodyOnly b (G n) (g' n)) : BodyOnly b F g := by
  obtain ⟨ρ,hρ,he⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hy⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg.comp hρ.tendsto_atTop)).exists_seq_tendsto_ae
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  unfold BodyOnly at ha ⊢
  filter_upwards [ae_all_iff.mpr ha,ae_restrict_of_ae_restrict_of_subset hs he,
    ae_restrict_of_ae_restrict_of_subset hs hy] with t ht hx hv
  have hu := (testPair (val Ω)).continuous.continuousAt.tendsto.comp hv
  exact tendsto_nhds_unique (hx.comp hτ.tendsto_atTop)
    (hu.congr' (Eventually.of_forall fun n => (ht (ρ (τ n))).symm))

private theorem dominated_zero {r d E F H : ℝ} {y : ℕ → ℝ}
    (hz : d = 0) (hv : Tendsto y atTop (𝓝 0))
    (hu : ∀ i, |d-r| ≤ E * ‖y i‖ * F * H) : r = 0 := by
  have hy : Tendsto (fun n => E * ‖y n‖ * F * H) atTop (𝓝 0) := by
    simpa using ((hv.norm.const_mul E).mul_const F).mul_const H
  have hq := ge_of_tendsto hy (Eventually.of_forall hu)
  rw [hz,zero_sub,abs_neg] at hq
  exact abs_nonpos_iff.mp hq

theorem drift_off_limit {P' : ℕ → V Ω T →L[ℝ] Load Ω T} {v : V Ω T →L[ℝ] Load Ω T}
    (hb : 0 ≤ b) (ha : ∀ n, DriftDistance (P' n) v (e n))
    (he : Tendsto e atTop (𝓝 0)) (u : V Ω T)
    (hz : ∀ n, ∀ᵐ t ∂volume.restrict (Icc b T), P' n u t = 0) :
    ∀ᵐ t ∂volume.restrict (Icc b T), v u t = 0 := by
  let hq := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  let ρ := hq.choose
  have hh := hq.choose_spec.2
  have hs : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [ae_all_iff.mpr hz,ae_restrict_of_ae_restrict_of_subset hs hh,
    ae_restrict_of_ae_restrict_of_subset hs (Lp.coeFn_zero ℝ 2 (time T)),
    ae_restrict_of_ae_restrict_of_subset hs (ae_all_iff.mpr (fun n => ha n u))]
      with t ht hx he₀ hr
  refine ContinuousLinearMap.ext fun z => ?_
  rw [he₀,Pi.zero_apply] at hx
  refine dominated_zero (d := 0) (E := ‖curl Ω‖) (F := ‖u t‖) (H := ‖val Ω z‖)
    rfl hx (fun i => ?_)
  exact (congrArg (fun f : X Ω →L[ℝ] ℝ => |f z - v u t z|) (ht (ρ i)).symm).trans_le
    (hr (ρ i) z)

end SingleControl.ImpulseGeneral
