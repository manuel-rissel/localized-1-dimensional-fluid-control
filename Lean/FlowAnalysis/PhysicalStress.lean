module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusConcentration

@[expose] public section

/-!
# Actual stress divergence and its concentration

This module uses genuine planar Fréchet derivatives.  It proves the product
rule identifying the divergence of a mixed symmetric stress with the sum of
the two transport terms for divergence-free fields.  It also proves that
uniform convergence of every derivative of the actual stress entries gives
the same convergence for their divergence.  No formal derivative symbols or
unproved identification with the quadratic term enter these statements.
-/

noncomputable section

namespace FlowAnalysis.PhysicalStress

open Concentration TorusConcentration Filter
open scoped Topology

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

def directional (f : Plane → ℝ) (d : Plane) : Plane → ℝ :=
  fun p => fderiv ℝ f p d

def divergence (u : Plane → Plane) (p : Plane) : ℝ :=
  directional (fun x => (u x).1) (1, 0) p + directional (fun x => (u x).2) (0, 1) p

def transport (u v : Plane → Plane) (p : Plane) : Plane := fderiv ℝ v p (u p)

def mixedStress (u v : Plane → Plane) (entry : Entry) (p : Plane) : ℝ :=
  LensRotation.mixedEntry entry (u p) (v p)

def stressDivergence (S : Entry → Plane → ℝ) (p : Plane) : Plane :=
  (directional (S .nn) (1, 0) p + directional (S .ne) (0, 1) p,
   directional (S .ne) (1, 0) p + directional (S .ee) (0, 1) p)

theorem clm_apply_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Plane →L[ℝ] E) (p : Plane) :
    A p = p.1 • A (1, 0) + p.2 • A (0, 1) := by
  have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
    ext <;> simp
  calc
    A p = A (p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane)) := congrArg A hp
    _ = _ := by rw [map_add, map_smul, map_smul]

theorem transport_first {u v : Plane → Plane} {p : Plane}
    (hv : DifferentiableAt ℝ v p) :
    (transport u v p).1 =
      (u p).1 * directional (fun x => (v x).1) (1, 0) p +
      (u p).2 * directional (fun x => (v x).1) (0, 1) p := by
  have h := clm_apply_coordinates (fderiv ℝ (fun x => (v x).1) p) (u p)
  simpa only [directional, transport, fderiv.fst hv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul] using h

theorem transport_second {u v : Plane → Plane} {p : Plane}
    (hv : DifferentiableAt ℝ v p) :
    (transport u v p).2 =
      (u p).1 * directional (fun x => (v x).2) (1, 0) p +
      (u p).2 * directional (fun x => (v x).2) (0, 1) p := by
  have h := clm_apply_coordinates (fderiv ℝ (fun x => (v x).2) p) (u p)
  simpa only [directional, transport, fderiv.snd hv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] using h

theorem directional_add {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (d : Plane) :
    directional (fun x => f x + g x) d p = directional f d p + directional g d p := by
  simp only [directional, fderiv_fun_add hf hg, add_apply]

theorem directional_mul {f g : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (d : Plane) :
    directional (fun x => f x * g x) d p =
      f p * directional g d p + g p * directional f d p := by
  change fderiv ℝ (f * g) p d = _
  rw [fderiv_mul hf hg]
  simp only [directional, add_apply,
    smul_apply, smul_eq_mul]

/-- The full product rule, before imposing either divergence constraint. -/
theorem mixedStress_divergence {u v : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    stressDivergence (mixedStress u v) p =
      transport u v p + transport v u p + divergence v p • u p + divergence u p • v p := by
  have hu₁ := hu.fst
  have hu₂ := hu.snd
  have hv₁ := hv.fst
  have hv₂ := hv.snd
  ext
  · change directional (fun x => (u x).1 * (v x).1 + (v x).1 * (u x).1) (1, 0) p +
      directional (fun x => (u x).1 * (v x).2 + (v x).1 * (u x).2) (0, 1) p = _
    rw [directional_add (hu₁.fun_mul hv₁) (hv₁.fun_mul hu₁) (1, 0),
      directional_add (hu₁.fun_mul hv₂) (hv₁.fun_mul hu₂) (0, 1),
      directional_mul hu₁ hv₁, directional_mul hv₁ hu₁,
      directional_mul hu₁ hv₂, directional_mul hv₁ hu₂]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      transport_first hu, transport_first hv, divergence]
    ring
  · change directional (fun x => (u x).1 * (v x).2 + (v x).1 * (u x).2) (1, 0) p +
      directional (fun x => (u x).2 * (v x).2 + (v x).2 * (u x).2) (0, 1) p = _
    rw [directional_add (hu₁.fun_mul hv₂) (hv₁.fun_mul hu₂) (1, 0),
      directional_add (hu₂.fun_mul hv₂) (hv₂.fun_mul hu₂) (0, 1),
      directional_mul hu₁ hv₂, directional_mul hv₁ hu₂,
      directional_mul hu₂ hv₂, directional_mul hv₂ hu₂]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      transport_second hu, transport_second hv, divergence]
    ring

/-- For actual solenoidal fields this is exactly the mixed Navier–Stokes
transport term, prior to applying the Leray projection. -/
theorem mixedStress_divergence_of_solenoidal {u v : Plane → Plane} {p : Plane}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hdu : divergence u p = 0) (hdv : divergence v p = 0) :
    stressDivergence (mixedStress u v) p = transport u v p + transport v u p := by
  rw [mixedStress_divergence hu hv, hdu, hdv]
  simp

theorem directional_contDiff {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (d : Plane) :
    ContDiff ℝ (⊤ : ℕ∞) (directional f d) :=
  (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right (by simp))

theorem stressDivergence_contDiff {S : Entry → Plane → ℝ}
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e)) :
    ContDiff ℝ (⊤ : ℕ∞) (stressDivergence S) :=
  ((directional_contDiff (hS .nn) (1, 0)).add (directional_contDiff (hS .ne) (0, 1))).prodMk
    ((directional_contDiff (hS .ne) (1, 0)).add (directional_contDiff (hS .ee) (0, 1)))

/-- Iterated actual derivatives are additive for smooth functions. -/
theorem directionalWord_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Plane → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (vs : List Plane) :
    directionalWord vs (fun p => f p + g p) =
      fun p => directionalWord vs f p + directionalWord vs g p := by
  induction vs generalizing f g with
  | nil => rfl
  | cons d vs ih =>
    have heq : (fun p => fderiv ℝ (fun q => f q + g q) p d) =
        fun p => fderiv ℝ f p d + fderiv ℝ g p d := by
      funext p
      simp only [fderiv_fun_add (hf.differentiable (by simp) p)
        (hg.differentiable (by simp) p), add_apply]
    simp only [directionalWord, heq]
    exact ih ((ContinuousLinearMap.apply ℝ E d).contDiff.comp
      (hf.fderiv_right (by simp))) ((ContinuousLinearMap.apply ℝ E d).contDiff.comp
      (hg.fderiv_right (by simp)))

theorem directionalWord_directional (f : Plane → ℝ) (d : Plane) (vs : List Plane) :
    directionalWord vs (directional f d) = directionalWord (d :: vs) f := rfl

theorem directionalWord_stressDivergence_first {S : Entry → Plane → ℝ}
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e)) (vs : List Plane) :
    directionalWord vs (fun p => (stressDivergence S p).1) = fun p =>
      directionalWord ((1, 0) :: vs) (S .nn) p +
      directionalWord ((0, 1) :: vs) (S .ne) p :=
  directionalWord_add (directional_contDiff (hS .nn) (1, 0))
    (directional_contDiff (hS .ne) (0, 1)) vs

theorem directionalWord_stressDivergence_second {S : Entry → Plane → ℝ}
    (hS : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (S e)) (vs : List Plane) :
    directionalWord vs (fun p => (stressDivergence S p).2) = fun p =>
      directionalWord ((1, 0) :: vs) (S .ne) p +
      directionalWord ((0, 1) :: vs) (S .ee) p :=
  directionalWord_add (directional_contDiff (hS .ne) (1, 0))
    (directional_contDiff (hS .ee) (0, 1)) vs

theorem tendstoUniformly_stressDivergence_first {ι : Type*} {l : Filter ι}
    {S : ι → Entry → Plane → ℝ} {s : Entry → Plane → ℝ}
    (hS : ∀ i e, ContDiff ℝ (⊤ : ℕ∞) (S i e))
    (hs : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (s e))
    (hlim : ∀ e vs, TendstoUniformly (fun i => directionalWord vs (S i e))
      (directionalWord vs (s e)) l) (vs : List Plane) :
    TendstoUniformly (fun i => directionalWord vs (fun p => (stressDivergence (S i) p).1))
      (directionalWord vs (fun p => (stressDivergence s p).1)) l := by
  simp_rw [directionalWord_stressDivergence_first (hS _),
    directionalWord_stressDivergence_first hs]
  exact (hlim .nn ((1, 0) :: vs)).add (hlim .ne ((0, 1) :: vs))

theorem tendstoUniformly_stressDivergence_second {ι : Type*} {l : Filter ι}
    {S : ι → Entry → Plane → ℝ} {s : Entry → Plane → ℝ}
    (hS : ∀ i e, ContDiff ℝ (⊤ : ℕ∞) (S i e))
    (hs : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (s e))
    (hlim : ∀ e vs, TendstoUniformly (fun i => directionalWord vs (S i e))
      (directionalWord vs (s e)) l) (vs : List Plane) :
    TendstoUniformly (fun i => directionalWord vs (fun p => (stressDivergence (S i) p).2))
      (directionalWord vs (fun p => (stressDivergence s p).2)) l := by
  simp_rw [directionalWord_stressDivergence_second (hS _),
    directionalWord_stressDivergence_second hs]
  exact (hlim .ne ((1, 0) :: vs)).add (hlim .ee ((0, 1) :: vs))

theorem directional_shift {f : Plane → ℝ} {L : ℝ}
    (hp : ∀ p n, f (p + Periodization.shift L n) = f p)
    (d p : Plane) (n : Periodization.Lattice) :
    directional f d (p + Periodization.shift L n) = directional f d p := by
  unfold directional
  rw [← fderiv_comp_add_right]
  congr 2
  exact funext (fun x => hp x n)

theorem stressDivergence_shift {S : Entry → Plane → ℝ} {L : ℝ}
    (hp : ∀ e p n, S e (p + Periodization.shift L n) = S e p)
    (p : Plane) (n : Periodization.Lattice) :
    stressDivergence S (p + Periodization.shift L n) = stressDivergence S p := by
  simp only [stressDivergence, directional_shift (hp _)]

def periodicLensDivergence (a : Circle) (L R η : ℝ) (φ : Plane → ℝ) : Plane → Plane :=
  stressDivergence (fun entry => periodicLensConvolution a L entry R η φ)

def periodicLensDivergenceLimit (a : Circle) (L : ℝ) (φ : Plane → ℝ) : Plane → Plane :=
  stressDivergence (fun entry => periodicLensLimit a L entry φ)

theorem periodicLensDivergence_contDiff (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (η : ℝ) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLensDivergence a L R η φ) :=
  stressDivergence_contDiff (fun e => periodicLensConvolution_contDiff a hL hR e η hc hφ)

theorem periodicLensDivergenceLimit_contDiff (a : Circle) {L : ℝ}
    (hL : 0 < L) {φ : Plane → ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicLensDivergenceLimit a L φ) :=
  stressDivergence_contDiff (fun e => periodicLensLimit_contDiff a hL e hc hφ)

theorem periodicLensDivergence_shift (a : Circle) (L R η : ℝ) (φ : Plane → ℝ)
    (p : Plane) (n : Periodization.Lattice) :
    periodicLensDivergence a L R η φ (p + Periodization.shift L n) =
      periodicLensDivergence a L R η φ p :=
  stressDivergence_shift (fun e => periodicLensConvolution_shift a L e R η φ) p n

theorem periodicLensDivergenceLimit_shift (a : Circle) (L : ℝ) (φ : Plane → ℝ)
    (p : Plane) (n : Periodization.Lattice) :
    periodicLensDivergenceLimit a L φ (p + Periodization.shift L n) =
      periodicLensDivergenceLimit a L φ p := by
  apply stressDivergence_shift
  intro e x m
  change Periodization.periodize L φ (x + Periodization.shift L m) * _ = _
  rw [Periodization.periodize_shift]
  rfl

/-- Actual physical lens stress divergence converges after every further
ordered derivative.  The one additional derivative is explicitly present
in the underlying stress estimate. -/
theorem tendstoUniformly_lensDivergence_first (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (vs : List Plane) :
    TendstoUniformly
      (fun i => directionalWord vs (fun p => (periodicLensDivergence a L R (η i) φ p).1))
      (directionalWord vs (fun p => (periodicLensDivergenceLimit a L φ p).1)) l :=
  tendstoUniformly_stressDivergence_first
    (fun i e => periodicLensConvolution_contDiff a hL hR e (η i) hc hφ)
    (fun e => periodicLensLimit_contDiff a hL e hc hφ)
    (fun e vs => TorusConcentration.tendstoUniformly_directionalWord a hL hR
      hadmissible hηlim e hc hφ vs) vs

theorem tendstoUniformly_lensDivergence_second (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (hadmissible : ∀ i, 0 < η i ∧ η i < R / 4) (hηlim : Tendsto η l (𝓝 0))
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (vs : List Plane) :
    TendstoUniformly
      (fun i => directionalWord vs (fun p => (periodicLensDivergence a L R (η i) φ p).2))
      (directionalWord vs (fun p => (periodicLensDivergenceLimit a L φ p).2)) l :=
  tendstoUniformly_stressDivergence_second
    (fun i e => periodicLensConvolution_contDiff a hL hR e (η i) hc hφ)
    (fun e => periodicLensLimit_contDiff a hL e hc hφ)
    (fun e vs => TorusConcentration.tendstoUniformly_directionalWord a hL hR
      hadmissible hηlim e hc hφ vs) vs

end FlowAnalysis.PhysicalStress
