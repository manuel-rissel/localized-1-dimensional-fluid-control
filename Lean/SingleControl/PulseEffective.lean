module

public import SingleControl.PulseWallFunctional
import Mathlib.Tactic.Positivity

/-!
# The effective wall load of an ordinary train

Each wall direction acts continuously on the curl of a test velocity.
Multiplication by the prescribed rates and restriction to the mesh
interval give a square-integrable load. Its primitive agrees with the
integrated arclength pairing on smooth streams.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace

variable {L δ T x y : ℝ} {m : ℕ} {A E Ω : Set Plane} {f : Frame L} {Y : Plane → Plane}
  {φ : Fin m → ℝ → ℝ} {d : ListData m} {D : Fin m → Scalar Ω →L[ℝ] ℝ}

def wallLoad (d : ListData m) (D : Fin m → Scalar Ω →L[ℝ] ℝ) (x y : ℝ) :=
  (Ioc x y).indicator (fun t => ∑ j, d.rate j t • D j)

def wallPrimitive (d : ListData m) (D : Fin m → Scalar Ω →L[ℝ] ℝ) (x y τ : ℝ) :=
  ∑ j, (∫ t in Ioc x y ∩ Iic τ, d.rate j t) • D j

private lemma indicator_of_continuous {W : Type*} [NormedAddCommGroup W]
    {F : ℝ → W} (hc : Continuous F) :
    MemLp ((Ioc x y).indicator F) 2 (volume.restrict (Icc 0 T)) := by
  have hF : MemLp F 2 (volume.restrict (Icc 0 T)) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    exact (hc.norm.pow 2).integrableOn_Icc
  exact hF.indicator measurableSet_Ioc

theorem wallLoad_memLp (hg : ∀ j, Continuous (d.rate j)) :
    MemLp (wallLoad d D x y) 2 (volume.restrict (Icc 0 T)) := by
  have hc : Continuous (fun t => ∑ j, d.rate j t • D j) :=
    continuous_finsetSum _ (fun j _ => (hg j).smul continuous_const)
  exact indicator_of_continuous (x := x) (y := y) (T := T) hc

theorem wallPrimitive_apply (hg : ∀ j, Continuous (d.rate j)) (hx : 0 ≤ x)
    (τ : ℝ) (w : Scalar Ω) :
    wallPrimitive d D x y τ w = ∫ t in Ioc 0 τ, wallLoad d D x y t w := by
  have he : (fun t => wallLoad d D x y t w) =
      (Ioc x y).indicator (fun t => ∑ j, d.rate j t * D j w) := by
    funext t
    by_cases ht : t ∈ Ioc x y <;>
      simp only [wallLoad,indicator,ht,ite_true,ite_false,sum_apply,
        smul_apply,smul_eq_mul,zero_apply]
  have hi : Ioc (0:ℝ) τ ∩ Ioc x y = Ioc x y ∩ Iic τ :=
    Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.trans_lt h.1.1,h.2⟩,h.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ioc,hi,
    integral_finsetSum (f := fun j t => d.rate j t * D j w) _ (fun j _ => ((hg j).mul continuous_const).integrableOn_Icc.mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self))]
  simp only [wallPrimitive,sum_apply,smul_apply,
    smul_eq_mul,integral_mul_const]

theorem wallPrimitive_smooth (tube : Tube f A E δ)
    {D : Fin m → Scalar (interior A) →L[ℝ] ℝ}
    (hd : ∀ j, WallFunctional tube Y d φ j (D j)) (hg : ∀ j, Continuous (d.rate j))
    (x y τ : ℝ) {ξ : Plane → ℝ} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    (hw : ∀ z ∈ frontier A, ξ z = 0) :
    wallPrimitive d D x y τ (tube.laplaceTest (hξ.of_le (by simp))) =
      tracePrefix f Y d φ ξ x y τ := by
  rw [tracePrefix,integral_finsetSum (f := fun j t => d.rate j t * response f Y d φ ξ j) _
    (fun j _ => ((hg j).mul continuous_const).integrableOn_Icc.mono_set
      (inter_subset_left.trans Ioc_subset_Icc_self))]
  simp only [wallPrimitive,sum_apply,smul_apply,
    smul_eq_mul,integral_mul_const]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hd j ξ hξ hw)

end SingleControl.Pulse.Cartesian
