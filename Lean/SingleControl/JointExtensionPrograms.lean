module
public import SingleControl.JointExtensionLoad
public import SingleControl.JointExtensionMasks

/-! # Uniform estimates for a sequence of alternating controls -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Pulse.Cartesian SingleControl.Calibration
variable {M : ℝ}

variable {s : ℝ} {W : Fin n → ℕ → ℝ → ℝ} {C : ℝ}


def scale (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def stagger (D : Fin n → L → ℝ → ℝ) (W : Fin n → ℕ → ℝ → ℝ) (m : ℕ) :=
  fun j y => D j y * W j m

structure Program (dom : Domain Ω Γ) (Y : H Ω) (φ : ℝ → ℝ) (w : BoundaryData c)
    (P : Fin n → BoundaryData c) (S : Finset (Fin n))
    (T s M : ℝ) (A : L → ℝ → ℝ) (D : Fin n → L → ℝ → ℝ)
    (W : Fin n → ℕ → ℝ → ℝ) (m : ℕ) where
  I : Set ℝ
  B : L → ℝ → ℝ
  H : C(L,Signals c T)
  bg : Cone.Background T T I B
  timed : ∀ j, Cone.Background T T I (stagger D W m j)
  signal : ListSignal w B S P (stagger D W m) H
  inner : I ⊆ Ioo 0 s
  total : ∀ y, Pulse.primitive (B y) T = Pulse.primitive (A y) T
  near : ∀ y t, |Pulse.primitive (B y) t - Pulse.primitive (A y) t| < scale m
  square : ∀ y, (∫ t in Icc 0 T, ‖B y t - A y t‖^2) ≤ scale m
  size : ∀ y t, ‖B y t‖ ≤ M
  extra : ∀ j y t, ‖stagger D W m j y t‖ ≤ M
  sim : Simulates dom Y φ 0 T B H

variable (r : ∀ m, Program dom Y φ w P S T s M A D W m)
  {σ : ℕ → ℕ} {y' : ℕ → L} {y : L}

include r in
theorem amplitudes (hσ : Tendsto σ atTop atTop) (ha : Cone.Background T T I A)
    (hu : TendstoUniformlyOn (fun j => A (y' j)) (A y) atTop (Icc 0 T)) :
    ∃ (u : ℕ → Lp ℝ 2 (time T)) (v : Lp ℝ 2 (time T)),
      ⇑v =ᵐ[time T] A y ∧ (∀ j, ⇑(u j) =ᵐ[time T] (r (σ j)).B (y' j)) ∧
      Tendsto u atTop (𝓝 v) := by
  obtain ⟨v,hv⟩ := amplitude_exists T (ha.valid y).smooth.continuous
  choose b hb using fun j => amplitude_exists T (ha.valid (y' j)).smooth.continuous
  choose u he using fun j => amplitude_exists T
    ((r (σ j)).bg.valid (y' j)).smooth.continuous
  refine ⟨u,v,hv,he,?_⟩
  have eq (j) : ‖u j - b j‖^2 ≤ scale (σ j) := by
    rw [Lp.norm_sq_eq_integral_norm_sq]
    refine Eq.trans_le (integral_congr_ae ?_) ((r (σ j)).square (y' j))
    filter_upwards [Lp.coeFn_sub (u j) (b j),he j,hb j] with t ht h₁ h₂
    rw [ht,Pi.sub_apply,h₁,h₂]
  have hz : Tendsto (fun j => ‖u j - b j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => Real.le_sqrt_of_sq_le (eq j)) ?_
    simpa using (scale_limit.comp hσ).sqrt
  have hd := tendsto_zero_iff_norm_tendsto_zero.mpr hz
  have h := hd.add (full_limit hv hb hu)
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

theorem primitive_limit {v : Lp ℝ 2 (time T)} {u : ℕ → Lp ℝ 2 (time T)}
    {β : ℝ → ℝ} {α : ℕ → ℝ → ℝ} (hv : ⇑v =ᵐ[time T] β)
    (hu : ∀ j, ⇑(u j) =ᵐ[time T] α j) (h : Tendsto u atTop (𝓝 v))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun j => Pulse.primitive (α j) t) atTop (𝓝 (Pulse.primitive β t)) := by
  obtain ⟨R,hR⟩ := interval_functional ht
  have he {b : Lp ℝ 2 (time T)} {q : ℝ → ℝ} (hb : ⇑b =ᵐ[time T] q) :
      R b = Pulse.primitive q t := by
    rw [hR]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right ht.2)) hb
  rw [← he hv]
  exact ((R.continuous.tendsto v).comp h).congr fun j => he (hu j)

include r in
theorem bound_load {f' : ℕ → Drive Ω T} {f : Drive Ω T}
    (hf : Tendsto f' atTop (𝓝 f)) (y' : ℕ → L) (σ : ℕ → ℕ) :
    ∃ R, ∀ m, ‖Cone.Rough.wallLoad dom 1 (f' m) ((r (σ m)).H (y' m))‖ ≤ R := by
  obtain ⟨R,hR⟩ := (((body Ω T).continuous.tendsto f).comp hf).norm.bddAbove_range
  let Q := (wallMap Ω T 1).comp (wallSignal dom c T)
  refine ⟨R + ‖Q‖ * ‖Lp.const 2 (time T) (M * ‖w‖ + ∑ j ∈ S, M * ‖P j‖)‖,?_⟩
  intro m
  have h₁ := (r (σ m)).signal.signalBound (M := M) (y' m)
    (fun t _ => (r (σ m)).size _ t) (fun j t _ => (r (σ m)).extra j _ t)
  exact (norm_add_le _ _).trans (add_le_add (hR (mem_range_self m))
    ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))))


end SingleControl.Reflection.Joint
