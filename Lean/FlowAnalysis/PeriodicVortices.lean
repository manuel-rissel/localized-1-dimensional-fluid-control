module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.TorusConcentration

@[expose] public section

/-!
# Physical periodic seed vortices and their actual mixed stress

Periodization preserves products when all fields are supported in a common
packet of radius `B` with `2B < L`. This file applies that proved fact to the
actual translated radial seed vortices. Consequently the periodic lens
kernel is globally the normalized mixed tensor of the actual periodic
vortices, not only a periodization of a formal tensor expression.
-/

open Set
open scoped Topology

namespace FlowAnalysis.PeriodicVortices

open FlowAnalysis.Periodization

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Entry := LensConcentration.Entry

def packetRadius (a : Circle) (R η : ℝ) : ℝ :=
  R + ‖LensRotation.rotation a ((2 * R - η) / 2, 0)‖

theorem smallW_support_norm {R : ℝ} (hR : 0 < R) (p : Plane)
    (hp : Cutoff.smallW R p ≠ 0) : ‖p‖ ≤ R := by
  have hq := Cutoff.smallW_tsupport_subset R (subset_tsupport (Cutoff.smallW R) hp)
  change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 at hq
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hR.le,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hR.le⟩

theorem vortexMinus_support (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ) (p : Plane)
    (hp : LensRotation.vortexMinus a R η p ≠ 0) : ‖p‖ ≤ packetRadius a R η := by
  have hq := smallW_support_norm hR
    (p + LensRotation.rotation a ((2 * R - η) / 2, 0)) hp
  calc
    ‖p‖ = ‖(p + LensRotation.rotation a ((2 * R - η) / 2, 0)) -
        LensRotation.rotation a ((2 * R - η) / 2, 0)‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖p + LensRotation.rotation a ((2 * R - η) / 2, 0)‖ +
        ‖LensRotation.rotation a ((2 * R - η) / 2, 0)‖ := norm_sub_le _ _
    _ ≤ packetRadius a R η := add_le_add hq le_rfl

theorem vortexPlus_support (a : Circle) {R : ℝ} (hR : 0 < R) (η : ℝ) (p : Plane)
    (hp : LensRotation.vortexPlus a R η p ≠ 0) : ‖p‖ ≤ packetRadius a R η := by
  have hq := smallW_support_norm hR
    (p - LensRotation.rotation a ((2 * R - η) / 2, 0)) hp
  calc
    ‖p‖ = ‖(p - LensRotation.rotation a ((2 * R - η) / 2, 0)) +
        LensRotation.rotation a ((2 * R - η) / 2, 0)‖ := by rw [sub_add_cancel]
    _ ≤ ‖p - LensRotation.rotation a ((2 * R - η) / 2, 0)‖ +
        ‖LensRotation.rotation a ((2 * R - η) / 2, 0)‖ := norm_add_le _ _
    _ ≤ packetRadius a R η := add_le_add hq le_rfl

theorem packetRadius_le_uniform (a : Circle) {R η : ℝ} (_hR : 0 < R)
    (hη : 0 < η) (hηR : η < R / 4) :
    packetRadius a R η ≤ (1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R := by
  have hpos : 0 ≤ (2 * R - η) / 2 := by linarith
  have hle : (2 * R - η) / 2 ≤ R := by linarith
  have hc : ‖(((2 * R - η) / 2, 0) : Plane)‖ ≤ R := by
    simpa only [Prod.norm_mk, Real.norm_eq_abs, abs_of_nonneg hpos, abs_zero,
      max_eq_left hpos] using hle
  have hnorm := ((LensRotation.rotation a : Plane →L[ℝ] Plane).le_opNorm
    (((2 * R - η) / 2, 0) : Plane)).trans
      (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  change ‖LensRotation.rotation a ((2 * R - η) / 2, 0)‖ ≤
    ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R at hnorm
  calc
    packetRadius a R η ≤ R + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖ * R :=
      add_le_add le_rfl hnorm
    _ = _ := by ring

def periodizeVector (L : ℝ) (v : Plane → Plane) (p : Plane) : Plane :=
  (periodize L (fun q => (v q).1) p, periodize L (fun q => (v q).2) p)

theorem fst_support_bound {B : ℝ} {v : Plane → Plane}
    (hv : ∀ p, v p ≠ 0 → ‖p‖ ≤ B) : ∀ p, (v p).1 ≠ 0 → ‖p‖ ≤ B := by
  intro p hp
  apply hv p
  intro hz
  exact hp (by rw [hz]; rfl)

theorem snd_support_bound {B : ℝ} {v : Plane → Plane}
    (hv : ∀ p, v p ≠ 0 → ‖p‖ ≤ B) : ∀ p, (v p).2 ≠ 0 → ‖p‖ ≤ B := by
  intro p hp
  apply hv p
  intro hz
  exact hp (by rw [hz]; rfl)

theorem periodizeVector_contDiff {L B : ℝ} (hL : 0 < L) {v : Plane → Plane}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hs : ∀ p, v p ≠ 0 → ‖p‖ ≤ B) :
    ContDiff ℝ (⊤ : ℕ∞) (periodizeVector L v) :=
  (contDiff_periodize hL (hasCompactSupport_of_support_bound (fst_support_bound hs)) hv.fst).prodMk
    (contDiff_periodize hL (hasCompactSupport_of_support_bound (snd_support_bound hs)) hv.snd)

theorem periodizeVector_shift (L : ℝ) (v : Plane → Plane) (p : Plane) (n : Lattice) :
    periodizeVector L v (p + shift L n) = periodizeVector L v p := by
  apply Prod.ext
  · exact periodize_shift L (fun q => (v q).1) p n
  · exact periodize_shift L (fun q => (v q).2) p n

theorem periodize_mixedEntry {L B : ℝ} (hL : 0 < L) (hsmall : 2 * B < L)
    (entry : Entry) {v w : Plane → Plane}
    (hv : ∀ p, v p ≠ 0 → ‖p‖ ≤ B) (hw : ∀ p, w p ≠ 0 → ‖p‖ ≤ B) :
    periodize L (fun p => LensRotation.mixedEntry entry (v p) (w p)) =
      fun p => LensRotation.mixedEntry entry (periodizeVector L v p) (periodizeVector L w p) := by
  have hv₁ := fst_support_bound hv
  have hv₂ := snd_support_bound hv
  have hw₁ := fst_support_bound hw
  have hw₂ := snd_support_bound hw
  have hvc₁ := hasCompactSupport_of_support_bound hv₁
  have hvc₂ := hasCompactSupport_of_support_bound hv₂
  have hwc₁ := hasCompactSupport_of_support_bound hw₁
  have hwc₂ := hasCompactSupport_of_support_bound hw₂
  cases entry with
  | nn =>
    change periodize L (fun p => (v p).1 * (w p).1 + (w p).1 * (v p).1) = _
    rw [periodize_add hL (f := fun p => (v p).1 * (w p).1)
      (g := fun p => (w p).1 * (v p).1) hvc₁.mul_right hwc₁.mul_right,
      periodize_mul hL hsmall hv₁ hw₁, periodize_mul hL hsmall hw₁ hv₁]
    rfl
  | ee =>
    change periodize L (fun p => (v p).2 * (w p).2 + (w p).2 * (v p).2) = _
    rw [periodize_add hL (f := fun p => (v p).2 * (w p).2)
      (g := fun p => (w p).2 * (v p).2) hvc₂.mul_right hwc₂.mul_right,
      periodize_mul hL hsmall hv₂ hw₂, periodize_mul hL hsmall hw₂ hv₂]
    rfl
  | ne =>
    change periodize L (fun p => (v p).1 * (w p).2 + (w p).1 * (v p).2) = _
    rw [periodize_add hL (f := fun p => (v p).1 * (w p).2)
      (g := fun p => (w p).1 * (v p).2) hvc₁.mul_right hwc₁.mul_right,
      periodize_mul hL hsmall hv₁ hw₂, periodize_mul hL hsmall hw₁ hv₂]
    rfl

def periodicVortexMinus (a : Circle) (L R η : ℝ) : Plane → Plane :=
  periodizeVector L (LensRotation.vortexMinus a R η)

def periodicVortexPlus (a : Circle) (L R η : ℝ) : Plane → Plane :=
  periodizeVector L (LensRotation.vortexPlus a R η)

theorem periodicVortexMinus_contDiff (a : Circle) {L R : ℝ} (hL : 0 < L)
    (hR : 0 < R) (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (periodicVortexMinus a L R η) :=
  periodizeVector_contDiff hL ((Cutoff.smallW_contDiff R).comp (contDiff_id.add contDiff_const))
    (vortexMinus_support a hR η)

theorem periodicVortexPlus_contDiff (a : Circle) {L R : ℝ} (hL : 0 < L)
    (hR : 0 < R) (η : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (periodicVortexPlus a L R η) :=
  periodizeVector_contDiff hL ((Cutoff.smallW_contDiff R).comp (contDiff_id.sub contDiff_const))
    (vortexPlus_support a hR η)

/-- The actual periodized lens tensor is globally the normalized mixed
stress of the actual periodic vortices, with every cross-image term excluded. -/
theorem periodicKernel_eq_mixed_periodicVortices (a : Circle) {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) (entry : Entry) (η : ℝ)
    (hsmall : 2 * packetRadius a R η < L) :
    TorusConcentration.periodicKernel a L entry R η = fun p =>
      LensRotation.mixedEntry entry (periodicVortexMinus a L R η p)
        (periodicVortexPlus a L R η p) / LensKernel.mass R η := by
  have heq : LensRotation.kernel a entry R η = fun p =>
      LensRotation.mixedEntry entry (LensRotation.vortexMinus a R η p)
        (LensRotation.vortexPlus a R η p) / LensKernel.mass R η :=
    funext (LensRotation.kernel_from_vortices a entry R η)
  change periodize L (LensRotation.kernel a entry R η) = _
  rw [heq]
  simp only [div_eq_mul_inv]
  rw [periodize_mul_const, periodize_mixedEntry hL hsmall entry
    (vortexMinus_support a hR η) (vortexPlus_support a hR η)]
  rfl

/-- A thickness-independent no-overlap condition works for the whole
admissible concentrating sequence. -/
theorem periodicKernel_eq_mixed_periodicVortices_uniform (a : Circle) {L R η : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hη : 0 < η) (hηR : η < R / 4) (entry : Entry)
    (hsmall : 2 * ((1 + ‖(LensRotation.rotation a : Plane →L[ℝ] Plane)‖) * R) < L) :
    TorusConcentration.periodicKernel a L entry R η = fun p =>
      LensRotation.mixedEntry entry (periodicVortexMinus a L R η p)
        (periodicVortexPlus a L R η p) / LensKernel.mass R η :=
  periodicKernel_eq_mixed_periodicVortices a hL hR entry η
    (by have h := packetRadius_le_uniform a hR hη hηR; linarith)

end
end FlowAnalysis.PeriodicVortices
