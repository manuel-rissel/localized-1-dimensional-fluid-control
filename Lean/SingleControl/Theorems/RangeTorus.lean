module
public import SingleControl.Theorems.RangeMean
public import SingleControl.Theorems.Main
public import SingleControl.PeriodicExtraModes

/-! # Linear observations on the physical torus from Theorem 2.3

The projection subtracts the constant mean before choosing coordinates.
Even when L measures only mean, the nonlinear control theorem is applied
with a genuine, positive-dimensional submersion.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.RangeReduction

open Set MeasureTheory FlowAnalysis ControlFoundations ControlFoundations.Registry
open ControlFoundations.SobolevObservations (forget)
open Planar.Periodic (V)
open SingleControl.PeriodicExtra
open SingleControl.Periodic (StrongSolution)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder

variable {r k : ℕ}

def torusObservation (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) (x : V r) :=
  compressed (removeMean r) L (x-v)

/-- The actual extension before restricting back to the terminal fibre. -/
theorem torus_formula (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) (x : V r) :
    ((coordinates (removeMean r) L).symm (torusObservation v L x)).val =
      L ((x-v) - constantVelocity r (spatialMean r (x-v))) :=
  compressed_value (removeMean r) L (x-v)

/-- The derivative maps the mean-zero variations onto the effective range,
and equality on the target fibre is equivalent to the original equations. -/
theorem torus_observation (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) :
    ContDiff ℝ 1 (torusObservation v L) ∧
    (∀ z, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ (torusObservation v L) v w = z) ∧
    (∀ x : V r, mean (forget r x.val) = mean (forget r v.val) →
       (torusObservation v L x = torusObservation v L v ↔ L x = L v)) := by
  obtain ⟨hc,hd⟩ := recentered (compressed (removeMean r) L) v
  refine ⟨hc,?_,fun x h => compressed_eq_iff _ _ x v ((fixed_sub_iff x v).mpr h)⟩
  intro z
  obtain ⟨w,hw,he⟩ := compressed_onto (removeMean r) L idempotent z
  refine ⟨w,(fixed_iff w).mp hw,?_⟩
  unfold torusObservation
  rw [hd,he]

theorem periodic_test (v : V r) (L : V r →L[ℝ] (Fin k → ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ G : V r → Fin n → ℝ, ContDiff ℝ 1 G ∧
      (∀ z, ∃ w : V r, mean (forget r w.val) = 0 ∧ fderiv ℝ G v w = z) ∧
      (∀ x : V r, mean (forget r x.val) = mean (forget r v.val) → G x = G v → L x = L v) := by
  obtain ⟨w,hw,hn⟩ := variation_ne_zero r
  obtain ⟨n,hp,A,hs,he⟩ := reduce (removeMean r) L idempotent hw hn
  obtain ⟨hc,hd⟩ := recentered A v
  refine ⟨n,hp,fun x => A (x-v),hc,?_,fun x h => he x v ((fixed_sub_iff x v).mpr h)⟩
  intro z
  obtain ⟨y,hy,he⟩ := hs z
  exact ⟨y,(fixed_iff y).mp hy, by rw [hd,he]⟩

variable {ν T b ε : ℝ} {x : L2} {f : ℝ → L2}
  {e : ℂ ≃ₗᵢ[ℝ] ℂ} {W : C(Torus, Plane)} {z : Plane} {a : ℝ}

theorem periodic_linear (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    (hx : Velocity x) (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (L : V r →L[ℝ] (Fin k → ℝ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          L y = L v := by
  obtain ⟨_,_,G,hg,hs,he⟩ := periodic_test v L
  obtain ⟨α,hα,hc,ht,u,hu,hm,y,hy,hd,hε',he'⟩ :=
    theorem_2_3 ha hi hw hν hb hT hε hx hf hr v hv hU G hg.contDiffOn hs
  refine ⟨α,hα,hc,ht,u,hu,hm,y,hy,hd,hε',he y ?_ he'⟩
  rw [hy,hv,hm T (right_mem_Icc.mpr (hb.trans hT.le))]

/-- All prescribed Fourier coefficients, including both complex parts
and both components, may be matched simultaneously. -/
theorem periodic_fourier (ha : 0 < a)
    (hi : InjOn toTorus {x : Plane | ActuatorFormula.radius (x-z) ≤ 3*a})
    (hw : Formula e W z a)
    (hν : 0 < ν) (hb : 0 ≤ b) (hT : b < T) (hε : 0 < ε)
    (hx : Velocity x) (hf : MemL2Hs (max 1 r - 1) T f)
    (hr : ∀ᵐ t ∂volume.restrict (Icc 0 T), IsReal (f t))
    (v : V r) (hv : mean (forget r v.val) = mean x + ∫ t in (0:ℝ)..T, mean (f t))
    {U : Set (V r)} (hU : U ∈ 𝓝 v) (S : Finset (ℤ × ℤ)) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ u : ℝ → L2, StrongSolution ν T r x (fun t => f t + α t • toL2 W) u ∧
        (∀ t ∈ Icc 0 T, mean (u t) = mean x + ∫ s in (0:ℝ)..t, mean (f s)) ∧
        ∃ y : V r, forget r y.val = u T ∧ y ∈ U ∧ hsNorm r (u T - forget r v.val) < ε ∧
          ∀ j ∈ S, coeff (u T) j = coeff (forget r v.val) j := by
  let L := ((modes S).comp (forget r)).domRestrict (V r)
  obtain ⟨α,hα,hc,ht,u,hu,hm,y,hy,hd,hε',he⟩ :=
    periodic_linear ha hi hw hν hb hT hε hx hf hr v hv hU L
  refine ⟨α,hα,hc,ht,u,hu,hm,y,hy,hd,hε',?_⟩
  rw [← hy]
  exact modes_eq_iff.mp he

end SingleControl.Theorems.RangeReduction
