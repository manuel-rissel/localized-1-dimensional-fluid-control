module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Multiplier
public import Planar.Linearised.Torus.PhysicalSpace
public import Planar.Linearised.Torus.Perturbation

/-! # Identification of the Hᵐ multiplier on arbitrary inputs

The pointwise formula passes from smooth fields to the closed real space
by continuity into the actual physical L² space. In particular the
nonlocal term at each order agrees with its order-zero realization.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic

open Set Filter MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense)
open Planar.Extras.TorusCurl (K)
variable {S : ℝ} {Y : ℝ → C(Torus, Plane)}
set_option maxHeartbeats 1200000

namespace Multiplier

def slot (i : Fin 2) : L2 →L[ℝ] Scalar :=
  (Complex.reCLM.compLpL 2 haar).comp (PiLp.proj 2 (fun _ : Fin 2 => Lp ℂ 2 haar) i)

def evaluate (h : SmoothPath S Y) (t : Time S) : L2 →L[ℝ] Scalar :=
  (product (coefficient h 0 t)).comp (slot 0) + (product (coefficient h 1 t)).comp (slot 1)

theorem evaluate_ae (h : SmoothPath S Y) (t : Time S) (v : L2) :
    ∀ᵐ q ∂haar, evaluate h t v q = ∑ i : Fin 2, (v i q).re * curlGradient Y t i q := by
  have ha (i : Fin 2) : ∀ᵐ q ∂haar, slot i v q = (v i q).re :=
    Complex.reCLM.coeFn_compLp (v i)
  have hp (i : Fin 2) : ∀ᵐ q ∂haar, product (coefficient h i t) (slot i v) q =
      (v i q).re * curlGradient Y t i q := by
    filter_upwards [product_ae (coefficient h i t) (slot i v), ha i] with q hq hk
    rw [hq, hk, mul_comm]
    rfl
  filter_upwards [hp 0, hp 1, Lp.coeFn_add (product (coefficient h 0 t) (slot 0 v))
    (product (coefficient h 1 t) (slot 1 v))] with q h₀ h₁ hs
  rw [Fin.sum_univ_two, ← h₀, ← h₁]
  exact hs

private theorem representative_eq (q : Torus) : toTorus (representative q) = q := by
  funext i
  fin_cases i <;> exact Quotient.out_eq _

theorem physical_multiplier (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : Space m) :
    physical m ((multiplier h m).op t v) = encode (evaluate h t (physical m v)) := by
  let A := (physical m).comp ((multiplier h m).op t)
  let B := encode.comp ((evaluate h t).comp (physical m))
  suffices he : ⇑A = ⇑B from congrFun he v
  apply (ofSmooth_dense m).equalizer A.continuous B.continuous
  funext w
  change physical m ((multiplier h m).op t (ofSmooth m w)) =
    encode (evaluate h t (physical m (ofSmooth m w)))
  obtain ⟨u, hu, hw⟩ := multiplier_smooth h m t w
  rw [hu]
  ext1 i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · apply Lp.ext
    filter_upwards [physical_ofSmooth_ae m u 0, physical_ofSmooth_ae m w 0,
      physical_ofSmooth_ae m w 1, encode_zero (evaluate h t (physical m (ofSmooth m w))),
      evaluate_ae h t (physical m (ofSmooth m w))] with q hq h₀ h₁ he hp
    rw [hq, he, hp, Fin.sum_univ_two, h₀, h₁, hw]
    simp [smul_inv_smul₀ period_pos.ne', representative_eq]
  · rw [encode_one]
    apply Lp.ext
    filter_upwards [physical_ofSmooth_ae m u 1, Lp.coeFn_zero ℂ 2 haar] with q hq hz
    rw [hq, hw, hz]
    simp

end Multiplier

theorem multiplier_ae (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : Space m) :
    (∀ᵐ q ∂haar, physical m ((multiplier h m).op t v) 0 q =
      ((∑ i : Fin 2, (physical m v i q).re * curlGradient Y t i q : ℝ) : ℂ)) ∧
      physical m ((multiplier h m).op t v) 1 = 0 := by
  rw [Multiplier.physical_multiplier]
  refine ⟨?_, encode_one _⟩
  filter_upwards [encode_zero (Multiplier.evaluate h t (physical m v)),
    Multiplier.evaluate_ae h t (physical m v)] with q hq he
  rw [hq, he]

/-- The same scalar correction appears after physical identification of
the reconstructed velocity, with no rescaling of the velocity values. -/
theorem multiplier_K (h : SmoothPath S Y) (m : ℕ) (t : Time S) (v : Space m) (w : Scalar)
    (hv : physical m v = K (encode w)) :
    physical m ((multiplier h m).op t v) = encode ((perturbation h).op t w) := by
  rw [Multiplier.physical_multiplier, hv]
  rfl

end Planar.Linearised.Periodic
