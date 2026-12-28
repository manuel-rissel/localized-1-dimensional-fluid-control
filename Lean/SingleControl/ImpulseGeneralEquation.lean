module
public import SingleControl.ImpulseGeneralExpansion
public import SingleControl.MeshFinalGrid
public import SingleControl.AppendixWallImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Impulse representation in the full graph test space -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Calibration (Grid derivative weighted integrated signedSamples)
variable {β : ℝ} {q : Cut dom T T γ h β C p l G P}


variable {t b : ℝ}

theorem rhs_split (l : VelocityInterpolation Ω K) (u : V Ω T) (F G : Load Ω T)
    (he : ∀ᵐ r ∂time T, ‖val Ω (u r)‖ ≤ L) (ht : t ∈ Icc 0 T) (z : X Ω) :
    (∫ r in (0:ℝ)..t, rhs l 1 u (F+G) r z) =
      (∫ r in (0:ℝ)..t, rhs l 1 u F r z) + ∫ r in (0:ℝ)..t, G r z := by
  have hm : MemLp (rhs l 1 u F) 2 (time T) := by
    apply MemLp.add _ (Lp.memLp F)
    exact velocityRHS_memLp l 1 (Lp.memLp u) MemLp.zero he
  have hi {f : ℝ → ℝ} (hf : MemLp f 2 (time T)) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (IntegrableOn.mono_set (hf.integrable (by norm_num)) (Icc_subset_Icc_right ht.2))
  refine Eq.trans ?_ (intervalIntegral.integral_add (hi (eval_memLp z hm))
    (hi (eval_memLp z (Lp.memLp G))))
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  apply ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  filter_upwards [Lp.coeFn_add F G] with r hr
  change velocityRHS l 1 0 u r z + (F+G) r z = (velocityRHS l 1 0 u r z + F r z) + G r z
  exact (congrArg (velocityRHS l 1 0 u r z + ·) (congrArg (fun f : X Ω →L[ℝ] ℝ => f z) hr)).trans
    (add_assoc _ _ _).symm

private theorem late_integral {y : ℝ → ℝ} (hi : IntegrableOn y (Icc 0 T)) (hb : 0 ≤ b) (ht : t ∈ Icc b T)
    (hz : ∀ᵐ r ∂volume.restrict (Icc b T), y r = 0) :
    (∫ r in (0:ℝ)..t, y r) = ∫ r in (0:ℝ)..b, y r := by
  have hi₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr
    (hi.mono_set (Icc_subset_Icc_right (ht.1.trans ht.2)))
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hi.mono_set (Icc_subset_Icc hb ht.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_of_le ht.1]
  suffices hu : (∫ r in Ioc b t, y r) = 0 from by rw [hu,add_zero]
  refine integral_eq_zero_of_ae ?_
  apply ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  exact hz

theorem constant_prefix (F : Load Ω T) (hb : 0 ≤ b) (ht : t ∈ Icc b T)
    (hz : ∀ᵐ r ∂volume.restrict (Icc b T), F r = 0) (z : X Ω) :
    (∫ r in (0:ℝ)..t, F r z) = ∫ r in (0:ℝ)..b, F r z := by
  refine late_integral ((eval_memLp z (Lp.memLp F)).integrable (by norm_num)) hb ht ?_
  filter_upwards [hz] with r hr
  exact congrArg (fun f : X Ω →L[ℝ] ℝ => f z) hr

def Prepared.grid (a : Prepared q D L N) :=
  Cut.grid a.control a.width a.small

def Prepared.changes (a : Prepared q D L N) (t : ℝ) (z : X (interior A)) :=
  (∫ r in (0:ℝ)..t, P q.jet r z) + a.grid.impulse t z

private theorem add_four {a b u v s r : ℝ} (ha : a = b) (hu : u = v+s) :
    a+u+r = b+v+(s+r) := by rw [ha,hu,add_assoc,add_assoc,add_assoc b v]

theorem Prepared.equation (a : Prepared q D L N)
    (ht : t ∈ Icc 0 T) (z : X (interior A)) :
    ⟪val (interior A) z,a.grid.U t⟫_ℝ = ⟪val (interior A) z,q.U 0⟫_ℝ +
      (∫ r in (0:ℝ)..t, rhs l 1 q.jet G r z) + a.changes t z := by
  have hu : ∀ᵐ r ∂time T, ‖val (interior A) (q.jet r)‖ ≤ L := by
    filter_upwards [a.grid.agrees,ae_restrict_mem measurableSet_Icc] with r hr hm
    rw [hr]
    exact a.uniform.energy r hm
  have hx : a.grid.U 0 = q.U 0 := initial a.control a.width a.small
  refine (a.grid.tested t ht z).trans ?_
  exact add_four (congrArg (fun v => ⟪val (interior A) z,v⟫_ℝ) hx)
    (rhs_split l q.jet G (P q.jet) hu ht z)

theorem Prepared.late (a : Prepared q D L N) (hb : 0 ≤ b)
    (hend : ∀ i, (p i).stop ≤ b)
    (hz : ∀ᵐ r ∂volume.restrict (Icc b T), P q.jet r = 0)
    (ht : t ∈ Icc b T) :
    a.changes t = a.changes b := by
  funext z
  exact congrArg₂ (· + ·) (constant_prefix _ hb ht hz z)
    (Mesh.impulse_late a.grid hend ht.1 z)

theorem Prepared.terminal (a : Prepared q D L N) :
    a.grid.U T = q.U T := by
  change Calibration.without dom p q.Q q.U T = _
  have ht (i) : T ∉ (p i).window := fun h => lt_irrefl _ (q.packed.inside i h).2
  rw [Calibration.without,active_off ht,map_zero,sub_zero]

end SingleControl.ImpulseGeneral
