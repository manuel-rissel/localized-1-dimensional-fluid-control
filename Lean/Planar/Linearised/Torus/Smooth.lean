module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Eulerian
public import Planar.Linearised.Torus.ReconstructionData
public import Planar.Linearised.Torus.TransportDerivativeTime
public import Planar.Linearised.Torus.TransportDerivativePointwise

/-! # Smoothness of the forced periodic Euler evolution

Each time derivative costs one spatial derivative. We induct on the
time order simultaneously in every spatial space. The initial condition
and the source are assumed smooth only in physical variables.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open scoped ContDiff Topology
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)}
variable {w : Scalar} {g : C(Time S,Scalar)}
local notation "I" => Time S
set_option maxHeartbeats 850000

def SmoothScalar (w : Scalar) : Prop :=
  ∃ f : C(Torus, ℝ), (⇑f =ᵐ[haar] ⇑w) ∧ ContDiff ℝ ∞ (scalarLift f)

def SmoothSource (g : C(Time S,Scalar)) : Prop :=
  ∃ f : ℝ → C(Torus,ℝ), (∀ r : Time S, (f r).toLp 2 haar ℝ = g r) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ)

theorem SmoothScalar.regular (hw : SmoothScalar w) (m : ℕ) : Regular m w :=
  (scalar_smooth_iff w).mp hw m

theorem SmoothSource.hs (hg : SmoothSource g) (hS : 0 ≤ S) (m : ℕ) : ContinuousHs m g := by
  obtain ⟨f,he,hf⟩ := hg
  obtain ⟨u,hu,he'⟩ := scalar_lift_smooth hS f hf m
  let v : C(I,Space m) :=
    ⟨fun r => u r,hu.continuousOn.comp_continuous continuous_subtype_val (fun r => r.property)⟩
  exact continuousHs_of_lift v (fun t => (he' _ t.property).trans (he t))

theorem SmoothSource.up_smooth (hg : SmoothSource g) (hS : 0 ≤ S) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun r => (hg.hs hS m).up (projIcc 0 S hS r)) (Icc 0 S) := by
  obtain ⟨f,he,hf⟩ := hg
  obtain ⟨u,hu,he'⟩ := scalar_lift_encode hS f hf m
  apply hu.congr
  intro r hr
  rw [projIcc_of_mem hS hr]
  apply physical_injective m
  exact ((show Regular m (g ⟨r,hr⟩) from
    (SmoothSource.hs (g := g) ⟨f,he,hf⟩ hS m).1 ⟨r,hr⟩).physical_up).trans
      ((congrArg encode (he ⟨r,hr⟩).symm).trans (he' r hr).symm)

namespace Operators
variable (A : Operators S Y)

def orbit (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) (m : ℕ) (r : ℝ) :=
  A.higher m (hw.regular m) (hg.hs A.flow.time m) (s,A.flow.transport.clip r)

theorem orbit_scalar (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) (m : ℕ) (r : ℝ) :
    scalar m (A.orbit hw hg s m r) = A.solution w g (s,A.flow.transport.clip r) :=
  A.higher_scalar m _ _ _ _

theorem orbit_derivative (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) (m : ℕ)
    (r : ℝ) (hr : r ∈ Icc 0 S) :
    HasDerivWithinAt (A.orbit hw hg s m)
      ((hg.hs A.flow.time m).up (A.flow.transport.clip r) -
        (correction A.path m).op (A.flow.transport.clip r) (A.orbit hw hg s m r) -
        A.advection m (A.flow.transport.clip r) (A.orbit hw hg s (m+1) r)) (Icc 0 S) r := by
  have he : A.flow.transport.clip r = ⟨r,hr⟩ := projIcc_of_mem A.flow.time hr
  unfold orbit
  rw [he]
  exact A.higher_derivative m (hw.regular m) (hg.hs A.flow.time m)
    (hw.regular (m+1)) (hg.hs A.flow.time (m+1)) s ⟨r,hr⟩

theorem orbit_smooth (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) (m : ℕ) :
    ContDiffOn ℝ ∞ (A.orbit hw hg s m) (Icc 0 S) := by
  rcases A.flow.time.eq_or_lt with h0 | hS
  · rw [show Icc (0:ℝ) S = {0} by rw [← h0,Icc_self]]
    apply (contDiffOn_const (c := A.orbit hw hg s m 0)).congr
    intro t ht
    rw [mem_singleton_iff.mp ht]
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact ((A.higher m (hw.regular m) (hg.hs A.flow.time m)).continuous.comp
      (continuous_const.prodMk A.flow.transport.clip_continuous)).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hS)]
    refine ⟨fun r hr => (A.orbit_derivative hw hg s m r hr).differentiableWithinAt,
      by simp,?_⟩
    have hd := ((contDiffOn_infty.mp (hg.up_smooth A.flow.time m) n).sub
      (A.smooth_correction m (ih m))).sub (A.smooth_advection m (ih (m+1)))
    apply hd.congr
    intro r hr
    exact (A.orbit_derivative hw hg s m r hr).derivWithin (uniqueDiffOn_Icc hS r hr)

/-- Joint smoothness in physical time and space up to both time endpoints. -/
theorem solution_smooth (hw : SmoothScalar w) (hg : SmoothSource g) (s : I) :
    ∃ f : ℝ → C(Torus,ℝ), (∀ t : I, (f t).toLp 2 haar ℝ = A.solution w g (s,t)) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Plane => scalarLift (f p.1) p.2) (Icc 0 S ×ˢ univ) := by
  obtain ⟨f,he,hf⟩ := reconstruct_smooth
    (S := S) (fun r => A.solution w g (s,A.flow.transport.clip r))
    (fun m => ⟨A.orbit hw hg s m,A.orbit_smooth hw hg s m,fun r _ => A.orbit_scalar hw hg s m r⟩)
  refine ⟨f,fun t => ?_,hf⟩
  have ht := he t t.property
  rw [Kernel.clip_eq] at ht
  exact Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) haar (f t)).trans ht)

end Operators
end Planar.Linearised.Periodic
