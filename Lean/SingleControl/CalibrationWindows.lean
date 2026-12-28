module
public import SingleControl.CalibrationMass
public import SingleControl.PulseRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous comparison field for disjoint boundary windows -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real SingleControl.Pulse
open scoped ContDiff
set_option maxHeartbeats 700000

variable {b : ℝ → ℝ} {r t s z R K d : ℝ}

open SingleControl.Pulse.Cylinder

variable {ι : Type} [Fintype ι] {L B D ρ δ ℓ e : ℝ}
  {q : ℝ → ℝ} {a : ι → ℝ → ℝ} {u : ι → ℝ}

/-- The width is measured in unscaled arclength. Each window may live on
several branches with the same central level. -/
structure Windows (L ℓ B : ℝ) (q : ℝ → ℝ) (u : ι → ℝ) (a : ι → ℝ → ℝ) : Prop where
  period : 0 < L
  width : 0 < ℓ
  nn : 0 ≤ B
  smooth : ∀ i, ContDiff ℝ ∞ (a i)
  periodic : ∀ i, Function.Periodic (a i) L
  unique : ∀ s i j, s ∈ tsupport (a i) → s ∈ tsupport (a j) → i = j
  level : ∀ i, |u i| ≤ B
  close : ∀ i s, s ∈ tsupport (a i) → |u i-q s| ≤ B*ℓ
  amplitude : ∀ i s, |a i s| ≤ B
  slope : ∀ i s, |deriv (a i) s| ≤ B/ℓ
  curvature : ∀ i s, |deriv (deriv (a i)) s| ≤ B/ℓ^2

variable (w : Windows L ℓ B q u a)

theorem off {v : ℝ → ℝ} (h : s ∉ tsupport v) :
    v s = 0 ∧ deriv v s = 0 ∧ deriv (deriv v) s = 0 :=
  ⟨Function.notMem_support.mp fun hx => h (subset_tsupport _ hx),
   Function.notMem_support.mp fun hx => h (tsupport_deriv_subset (subset_tsupport _ hx)),
   Function.notMem_support.mp fun hx =>
     h (tsupport_deriv_subset (tsupport_deriv_subset (subset_tsupport _ hx)))⟩

include w in
theorem Windows.sum_bound {g : ι → ℝ} (hK : 0 ≤ K)
    (h₀ : ∀ i, s ∉ tsupport (a i) → g i = 0)
    (hg : ∀ i, s ∈ tsupport (a i) → |g i| ≤ K) : |∑ i, g i| ≤ K := by
  by_cases hs : ∃ i, s ∈ tsupport (a i)
  · obtain ⟨i,hi⟩ := hs
    rw [Finset.sum_eq_single i (fun j _ hj => h₀ j (fun h => hj (w.unique s j i h hi)))
      (by simp)]
    exact hg i hi
  rw [Finset.sum_eq_zero (fun i _ => h₀ i (fun h => hs ⟨i,h⟩)),abs_zero]
  exact hK

def wall (a : ι → ℝ → ℝ) (s : ℝ) := ∑ i, a i s

include w in
theorem Windows.wall_bound (s : ℝ) : |wall a s| ≤ B :=
  w.sum_bound (s := s) w.nn (fun _ h => (off h).1) fun i _ => w.amplitude i s

namespace Preparation
variable (p : Preparation b)

def model (a : ι → ℝ → ℝ) (u : ι → ℝ) : Field :=
  fun t s z => ∑ i, a i s * (p.cells (u i)).H t z

include w in
theorem valid : Valid D L (p.model a u) := by
  refine ⟨Continuous.continuousOn ?_,fun t _ z _ s => ?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((w.smooth i).continuous.comp continuous_snd.fst).mul
        ((p.cells (u i)).cont.comp (continuous_fst.prodMk continuous_snd.snd))
  · exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (w.periodic i s)

theorem initial (s : ℝ) (hz : 0 ≤ z) : p.model a u 0 s z = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [(p.cells _).init _ hz,mul_zero]

theorem edge (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) : p.model a u t s 0 = wall a s * b t := by
  simp only [model,wall,Finset.sum_mul,fun i => (p.cells (u i)).wall t ht]

def jet (w : Windows L ℓ B q u a) (D : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (s : ℝ)
    (hz : 0 < z) : Jet (p.model a u) D t s z where
  time := ∑ i, a i s * (p.cells (u i)).Ht t z
  tangent := fun y => ∑ i, deriv (a i) y * (p.cells (u i)).H t z
  normal := fun y => ∑ i, a i s * (p.cells (u i)).Hz t y
  ss := ∑ i, deriv (deriv (a i)) s * (p.cells (u i)).H t z
  zz := ∑ i, a i s * ((p.cells (u i)).Ht t z - u i*b t*(p.cells (u i)).Hz t z)
  dt := HasDerivAt.fun_sum fun i _ => ((p.cells _).time t ht z hz).const_mul _
  ds y := HasDerivAt.fun_sum fun i _ =>
    (((w.smooth i).differentiable (by simp) y).hasDerivAt).mul_const _
  dz y hy := HasDerivAt.fun_sum fun i _ =>
    ((p.cells _).space t (Ioo_subset_Icc_self ht) y hy.1).const_mul _
  dss := HasDerivAt.fun_sum fun i _ =>
    (((contDiff_infty_iff_deriv.mp (w.smooth i)).2.differentiable (by simp) s).hasDerivAt).mul_const _
  dzz := HasDerivAt.fun_sum fun i _ =>
    ((p.cells _).pde t (Ioo_subset_Icc_self ht) z hz).const_mul _

end Preparation

end SingleControl.Calibration
