module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.TransportDerivativeSmooth

/-! # The Eulerian differential equation at integer Sobolev orders

The primitive identity on the smooth domain passes to arbitrary Hᵐ⁺¹
data by density and continuity. Differentiation in Hᵐ then gives the
Eulerian equation even at the two ends, with one-sided derivatives.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space SmoothField ofSmooth ofSmooth_dense)
open RealSobolevScale (lower lower_ofSmooth)
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
local notation "U" => A.aux.spatial A.flow.time (clock S)
local notation "L" => (fun m => lower m (m+1) (Nat.le_succ m))
set_option maxHeartbeats 300000

private theorem forward_integrand (m : ℕ) (K : Kernel S (Space m)) (b : I) :
    Continuous (fun p : Space (m+1) × ℝ => K.op b (K.clip p.2)
      (A.advection m (K.clip p.2) p.1)) :=
  K.strong.comp
    ((continuous_const.prodMk (K.clip_continuous.comp continuous_snd)).prodMk
      ((A.advection_strong m).comp
        ((K.clip_continuous.comp continuous_snd).prodMk continuous_fst)))

private theorem forward_integral_aux (m : ℕ) (b t : I) (K : Kernel S (Space m))
    (hu : ∀ w : SmoothField, K.op b t (ofSmooth m w) =
      K.op b (K.clip 0) (ofSmooth m w) +
      ∫ r in (0:ℝ)..(t:ℝ), K.op b (K.clip r)
        (A.advection m (K.clip r) (ofSmooth (m+1) w)))
    (v : Space (m+1)) :
    K.op b t (L m v) =
      K.op b (K.clip 0) (L m v) +
      ∫ r in (0:ℝ)..(t:ℝ), K.op b (K.clip r)
        (A.advection m (K.clip r) v) := by
  refine (ofSmooth_dense _).induction_on v ?_ ?_
  · apply isClosed_eq ((K.op b t).continuous.comp (L m).continuous)
    apply Continuous.add ((K.op b (K.clip 0)).continuous.comp (L m).continuous)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun y r => K.op b (K.clip r) (A.advection m (K.clip r) y))
      (A.forward_integrand m K b) continuous_const
  · intro w
    simpa only [lower_ofSmooth] using hu w

theorem forward_integral (m : ℕ) (b t : I) (v : Space (m+1)) :
    (U m).op b t (L m v) =
      (U m).op b ((U m).clip 0) (L m v) +
      ∫ r in (0:ℝ)..(t:ℝ), (U m).op b ((U m).clip r)
        (A.advection m ((U m).clip r) v) :=
  A.forward_integral_aux m b t (U m) (A.forward_smooth_integral m b t) v


private theorem derivative_of_integral {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Kernel S E) (J : X →L[ℝ] E) (D : I → X →L[ℝ] E)
    (hd : Continuous (fun p : I × X => D p.1 p.2)) (b t : I) (v : X)
    (hu : ∀ a : I, K.op b a (J v) = K.op b (K.clip 0) (J v) +
      ∫ r in (0:ℝ)..(a:ℝ), K.op b (K.clip r) (D (K.clip r) v)) :
    HasDerivWithinAt (fun r => K.op b (K.clip r) (J v)) (K.op b t (D t v)) (Icc 0 S) t := by
  let d := fun r => K.op b (K.clip r) (D (K.clip r) v)
  have hc : Continuous d := K.strong.comp
    (((continuous_const (y := b)).prodMk K.clip_continuous).prodMk
      (hd.comp (K.clip_continuous.prodMk (continuous_const (y := v)))))
  have hp := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (K.op b (K.clip 0) (J v))
  rw [show d t = K.op b t (D t v) by simp only [d, Kernel.clip_eq]] at hp
  refine hp.hasDerivWithinAt.congr ?_ ?_
  · intro r hr
    have he := hu (K.clip r)
    rw [show (K.clip r : ℝ) = r from
      congrArg Subtype.val (projIcc_of_mem K.time hr)] at he
    exact he
  · rw [Kernel.clip_eq]
    exact hu t

/-- With the observation time fixed, variation of the time of the datum
gives the positive transport generator. -/
theorem forward_derivative (m : ℕ) (b t : I) (v : Space (m+1)) :
    HasDerivWithinAt (fun r => (U m).op b ((U m).clip r) (L m v))
      ((U m).op b t (A.advection m t v)) (Icc 0 S) t :=
  derivative_of_integral (U m) (L m) (A.advection m) (A.advection_strong m)
    b t v (fun a => A.forward_integral m b a v)

theorem eulerian_derivative (m : ℕ) {N : Perturbation S (Space m)}
    {x : Space m} {g : C(I,Space m)} {s : I} {w : I → Space m}
    (h : (U m).Mild N x g s w) (t : I) (y : Space (m+1)) (he : w t = L m y) :
    HasDerivWithinAt (fun r => w ((U m).clip r))
      (g t - N.op t (w t) - A.advection m t y) (Icc 0 S) t := by
  have hu := A.aux.spatial_laws A.flow.time (clock S) m
  apply h.eulerian_derivative hu t
  rw [he]
  simpa only [hu.diag] using A.forward_derivative m t t y

end Planar.Linearised.Periodic.Operators
