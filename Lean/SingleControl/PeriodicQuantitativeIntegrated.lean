module
public import SingleControl.PeriodicQuantitativeKinetic
public import SingleControl.PeriodicQuantitativePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integrated Gronwall bound for the two-viscosity comparison -/

@[expose] public noncomputable section
namespace SingleControl.PeriodicQuantitative
open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev
open PhysicalForcedReference PhysicalSobolevLowering
open scoped Topology
attribute [local irreducible] TorusSobolev.HasOrder
variable {j m : ℕ} {l ν μ L T a b B : ℝ}

def comparison (j : ℕ) (hl : 0 < l) (hL : 0 < L) : Comparison j l L :=
  match j with
  | 0 => kinetic hl hL
  | k+1 => positive (Nat.succ_pos k) hl L

def trajectory (j : ℕ) (u : Reference ν T) (v : Reference μ T) (t : ℝ) :=
  gap j (u.state t) (v.state t)

def loadGap (j : ℕ) (u : Reference ν T) (v : Reference μ T) (t : ℝ) :=
  gap (j-1) (field u.force t) (field v.force t)

def total (j : ℕ) (u : Reference ν T) (v : Reference μ T) :=
  ∫ t in Icc 0 T, loadGap j u v t

def density (j : ℕ) (u : Reference ν T) (v : Reference μ T) (t : ℝ) :=
  weight j (u.state t) (v.state t)

theorem cont_load (j : ℕ) (u : Reference ν T) (v : Reference μ T) :
    Continuous (loadGap j u v) :=
  ((field_contDiff u.force _).continuous.sub (field_contDiff v.force _).continuous).norm.pow 2

theorem cont_trajectory (j : ℕ) (u : Reference ν T) (v : Reference μ T) :
    ContinuousOn (trajectory j u v) (Icc 0 T) :=
  ((u.state_continuousOn j).sub (v.state_continuousOn j)).norm.pow 2

theorem cont_density (j : ℕ) (u : Reference ν T) (v : Reference μ T) :
    ContinuousOn (density j u v) (Icc 0 T) :=
  ((u.state_continuousOn _).norm.pow 2).add ((v.state_continuousOn _).norm.pow 2)

theorem total_nn (j : ℕ) (u : Reference ν T) (v : Reference μ T) : 0 ≤ total j u v :=
  integral_nonneg fun _ => sq_nonneg _

theorem Comparison.integrated (P : Comparison j l L)
    (hν : ν ∈ Icc l L) (hμ : μ ∈ Icc l L) (ha : a ∈ Icc 0 T)
    (u : Reference ν T) (v : Reference μ T) {t : ℝ} (ht : t ∈ Icc a T) :
    P.E (u.state t - v.state t) + P.d * (∫ s in Icc a t, trajectory (j+1) u v s) ≤
    Real.exp ((T-a)*P.a + P.c * (∫ s in Icc a T, density j u v s)) *
      (P.E (u.state a - v.state a) +
        (P.r * (∫ s in Icc a T, loadGap j u v s) +
          P.q * (ν-μ)^2 * (∫ s in Icc a T, density j u v s))) := by
  have hs : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  let E := fun s => P.E (u.state s - v.state s)
  have hc : ContinuousOn E (Icc a T) := by
    intro r hr
    obtain ⟨_,hd,_⟩ := P.law hν hμ u v r (hs hr)
    exact hd.continuousAt.continuousWithinAt
  have hw := (cont_density j u v).mono hs
  have hH := (cont_trajectory (j+1) u v).mono hs
  have hF := (cont_load j u v).continuousOn (s := Icc a T)
  have h := ControlFoundations.ForcedEnergyEstimate.dissipative_gronwall (∅ : Finset ℝ)
    (E' := deriv E)
    (A := fun s => P.a + P.c * density j u v s)
    (H := fun s => P.d * trajectory (j+1) u v s)
    (F := fun s => P.r * loadGap j u v s + P.q * (ν-μ)^2 * density j u v s)
    hc (P.nonneg _) (fun s hs' _ => by
      obtain ⟨_,hd,_⟩ := P.law hν hμ u v s (hs (Ioo_subset_Icc_self hs'))
      exact hd.differentiableAt.hasDerivAt)
    ((continuousOn_const.add (continuousOn_const.mul hw)).integrableOn_compact isCompact_Icc)
    ((continuousOn_const.mul hH).integrableOn_compact isCompact_Icc)
    (((continuousOn_const.mul hF).add (continuousOn_const.mul hw)).integrableOn_compact isCompact_Icc)
    (fun _ => add_nonneg P.ha (mul_nonneg P.hc (weight_nn j _ _)))
    (fun _ => mul_nonneg P.hd.le (sq_nonneg _))
    (fun _ => add_nonneg (mul_nonneg P.hr (sq_nonneg _))
      (mul_nonneg (mul_nonneg P.hq (sq_nonneg _)) (weight_nn j _ _)))
    (fun _ hr _ => continuousAt_const.add (continuousAt_const.mul (hw.continuousAt
      (Icc_mem_nhds hr.1 hr.2))))
    (fun _ hr _ => continuousAt_const.mul (hH.continuousAt (Icc_mem_nhds hr.1 hr.2)))
    (fun _ hr _ => (continuousAt_const.mul (cont_load j u v).continuousAt).add
      (continuousAt_const.mul (hw.continuousAt (Icc_mem_nhds hr.1 hr.2))))
    (fun s hs' _ => by
      obtain ⟨_,hd,he⟩ := P.law hν hμ u v s (hs (Ioo_subset_Icc_self hs'))
      rw [show deriv E s = _ from hd.deriv]
      exact he) ht
  have hi := hw.intervalIntegrable_of_Icc (μ := volume) ha.2
  have hj := hF.intervalIntegrable_of_Icc (μ := volume) ha.2
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hj.const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  simpa only [intervalIntegral.integral_of_le ha.2,intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc] using h

end SingleControl.PeriodicQuantitative
