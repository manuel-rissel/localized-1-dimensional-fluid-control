module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Clock
public import Planar.Linearised.Torus.Descent
public import Planar.Linearised.Torus.Motion
public import Planar.Linearised.Torus.Suspend

/-! # The flow of an arbitrary smooth incompressible periodic path

Change time before suspension, then return to physical time by the
integral identity. No extension of the input beyond [0,S] is required.
The clock is auxiliary. Uniqueness holds in physical time.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic
open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open Planar.Interior.SmoothFlow Planar.Interior.Passage
open FlowAnalysis.Periodization (shift)
open scoped ContDiff
set_option maxHeartbeats 1400000

variable {S : ℝ} {Y : ℝ → C(Torus,Plane)}
local notation "I" => Time S

def Solenoidal (S : ℝ) (Y : ℝ → C(Torus,Plane)) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x, divergence (lift (Y t)) x = 0

def rescaled (S : ℝ) (Y : ℝ → C(Torus,Plane)) (r : ℝ) (x : Plane) :=
  deriv (Clock.σ S) r • lift (Y (Clock.σ S r)) x

theorem smooth_rescaled (hS : 0 ≤ S) (h : SmoothPath S Y) :
    ContDiff ℝ ∞ (Function.uncurry (rescaled S Y)) := by
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Plane => lift (Y (Clock.σ S p.1)) p.2) :=
    contDiffOn_univ.mp (h.comp (((Clock.smooth S).comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn (fun p _ => ⟨Clock.mem hS _,mem_univ _⟩))
  exact ((contDiff_infty_iff_deriv.mp (Clock.smooth S)).2.comp contDiff_fst).smul hv

theorem rescaled_solenoidal (hS : 0 ≤ S) (h : SmoothPath S Y) (hd : Solenoidal S Y)
    (r : ℝ) (x : Plane) : divergence (rescaled S Y r) x = 0 := by
  have hv : ContDiff ℝ ∞ (lift (Y (Clock.σ S r))) := h.slice ⟨_,Clock.mem hS r⟩
  exact (PeriodicCoreField.divergence_const_smul hv (deriv (Clock.σ S) r) x).trans
    (mul_eq_zero_of_right _ (hd _ (Clock.mem hS r) x))

theorem suspend_path (hS : 0 ≤ S) (h : SmoothPath S Y) :
    ∃ Z : VectorField (ℝ × Plane), (∀ p, (Z.value p).1 = 1) ∧
      (∀ r x, (Z.value (r,x)).2 = rescaled S Y r x) ∧
      ∀ r b x n, motionMap Z r b (x + shift period n) = motionMap Z r b x + shift period n := by
  apply periodic_suspension _ (smooth_rescaled hS h)
  · intro r
    funext x
    simp only [rescaled,period,Clock.periodic S r,Clock.deriv_periodic S r]
  · intro r x n
    exact congrArg (fun q => deriv (Clock.σ S) r • Y (Clock.σ S r) q)
      (PeriodGeometry.toTorus_shift period x n)

/-- Uniqueness on the entire closed physical interval, for any initial time. -/
theorem particle_unique (h : SmoothPath S Y) (s : I) {z w : ℝ → Plane}
    (hz : ∀ t ∈ Icc 0 S, HasDerivWithinAt z (lift (Y t) (z t)) (Icc 0 S) t)
    (hw : ∀ t ∈ Icc 0 S, HasDerivWithinAt w (lift (Y t) (w t)) (Icc 0 S) t)
    (he : z s = w s) : EqOn z w (Icc 0 S) := by
  have hS := s.property.1.trans s.property.2
  obtain ⟨Z,hc,hu,_⟩ := suspend_path hS h
  let g := fun (v : ℝ → Plane) (r : ℝ) => (r,v (Clock.σ S r))
  have hg (v : ℝ → Plane)
      (hv : ∀ t ∈ Icc 0 S, HasDerivWithinAt v (lift (Y t) (v t)) (Icc 0 S) t)
      (r : ℝ) : HasDerivAt (g v) (Z.value (g v r)) r := by
    have hd := (hv _ (Clock.mem hS r)).scomp_hasDerivAt r
      (((Clock.smooth S).differentiable (by simp) r).hasDerivAt) (Clock.mem hS)
    have hi : Z.value (g v r) = (1,rescaled S Y r (v (Clock.σ S r))) :=
      Prod.ext (hc _) (hu _ _)
    rw [hi]
    exact (hasDerivAt_id' r).prodMk hd
  have h0 : g z (Clock.inv S s) = g w (Clock.inv S s) := by
    simp only [g,Clock.right_inv s.property,he]
  have huq := ODE_solution_unique_univ (v := fun _ => Z.value) (s := fun _ => Set.univ)
    (fun _ => Z.value_lipschitz.lipschitzOnWith)
    (fun r => ⟨hg z hz r,mem_univ _⟩) (fun r => ⟨hg w hw r,mem_univ _⟩) h0
  intro t ht
  simpa only [g,Clock.right_inv ht] using congrArg Prod.snd (congrFun huq (Clock.inv S t))

def clock (S : ℝ) : C(Time S,ℝ) :=
  ⟨fun t => Clock.inv S t,(Clock.continuous_inv S).comp continuous_subtype_val⟩

structure Operators (S : ℝ) (Y : ℝ → C(Torus,Plane)) where
  path : SmoothPath S Y
  div : Solenoidal S Y
  aux : Auxiliary
  flow : Flow S haar
  agrees : ∀ t s x, flow.Φ t s (toTorus x) = toTorus (aux.B (clock S t) (clock S s) x)
  trajectory : ∀ t s : Time S, ∀ x, HasDerivWithinAt
    (fun r => aux.B (Clock.inv S r) (clock S s) x)
    (lift (Y t) (aux.B (clock S t) (clock S s) x)) (Icc 0 S) t

/-- All flow data are constructed from the prescribed field. -/
theorem moving_operators (hS : 0 ≤ S) (h : SmoothPath S Y) (hd : Solenoidal S Y) :
    Nonempty (Operators S Y) := by
  obtain ⟨Z,hz,he,hp⟩ := suspend_path hS h
  have det := motion_det (smooth_rescaled hS h) (rescaled_solenoidal hS h hd) hz he
  let A : Auxiliary := ⟨motionMap Z,motion_smooth Z,hp,motion_identity Z,motion_comp hz,
    fun t s => det s t,fun t s => motion_area hz s t (det s t)⟩
  let M := fun t s : I => A.B (clock S t) (clock S s)
  have hj : Continuous (fun p : (I × I) × Plane => M p.1.1 p.1.2 p.2) :=
    A.smooth.continuous.comp ((((clock S).continuous.comp continuous_fst.fst).prodMk
      ((clock S).continuous.comp continuous_fst.snd)).prodMk continuous_snd)
  obtain ⟨F,hl⟩ := descend hS M hj (fun _ _ => A.equivariant _ _)
    (fun _ => A.identity _) (fun _ _ _ => A.compose _ _ _) (fun _ _ => A.area _ _)
  refine ⟨⟨h,hd,A,F,hl,?_⟩⟩
  intro t s x
  exact Clock.transfer (W := fun a => lift (Y a)) (z := fun r => A.B r (clock S s) x)
    h.continuousOn (fun r => motion_deriv hz he (clock S s) r x) t.property

end Planar.Linearised.Periodic
