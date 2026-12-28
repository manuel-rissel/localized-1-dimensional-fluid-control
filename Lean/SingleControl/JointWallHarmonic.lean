module
public import SingleControl.JointWallFlux
public import SingleControl.ConeDataStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform and continuous dependence of the harmonic velocity on a scalar amplitude -/
@[expose] public noncomputable section
namespace SingleControl.JointWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.Injection
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 500000

variable {Ω Γ : Set Plane} {a b t d T η ε : ℝ} {c : Arcs Ω Γ} {m : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]


variable {F U : ℝ → H Ω} {x : Solenoidal Ω} {q z : Scalar Ω}


variable {ψ : Plane → ℝ} {P : Set (Data Ω T)} {n : ℕ}


open Planar.WallData (read read_ae)
variable {G : ℝ → H Ω} {z' : ℝ → Scalar Ω} {g : Signals c d}


variable {A : K → ℝ → ℝ} {f : Drive Ω d} {M C : ℝ} {l : VelocityInterpolation Ω C}


theorem harmonic_bound (dom : Domain Ω Γ) (hY : ProfileLift m Y) :
    ∃ B ≥ 0, ∀ᵐ x ∂volume.restrict Ω, ‖Y x‖ ≤ B := by
  obtain ⟨u,hu,he⟩ := hY.smooth
  obtain ⟨B,hB⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hu.continuous.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [he,ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
  rw [hx]
  exact (hB x (subset_closure hx')).trans (le_max_left _ _)

theorem harmonic_family (dom : Domain Ω Γ) (hY : ProfileLift m Y) [CompactSpace K]
    (hA : Continuous (fun i : K × ℝ => A i.1 i.2)) (d : ℝ) :
    ∃ M ≥ 0, (∀ k, Velocity d M (fun t => A k t • Y)) ∧
      ∃ D : C(K × K,Lp ℝ 2 (time d)), (∀ k, D (k,k) = 0) ∧ ∀ k p,
        VelocityDistance (fun t => A k t • Y) (fun t => A p t • Y) (D (k,p)) := by
  obtain ⟨B,hB,hy⟩ := harmonic_bound dom hY
  obtain ⟨R,hR⟩ := (isCompact_univ.prod (isCompact_Icc (a := 0) (b := d))).exists_bound_of_continuousOn
    hA.continuousOn
  refine ⟨max R 0 * B,mul_nonneg (le_max_right _ _) hB,?_,?_⟩
  · intro k
    have hc : Continuous (A k) := hA.comp (continuous_const.prodMk continuous_id)
    refine ⟨(hc.smul continuous_const).aestronglyMeasurable,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hy,Lp.coeFn_smul (A k t) Y] with x hx hx'
    rw [hx',Pi.smul_apply,norm_smul]
    exact mul_le_mul ((hR (k,t) ⟨mem_univ _,ht⟩).trans (le_max_left _ _))
      hx (norm_nonneg _) (le_max_right _ _)
  have hd : Continuous (fun i : (K × K) × ℝ => |A i.1.1 i.2 - A i.1.2 i.2| * B) :=
    ((hA.comp (continuous_fst.fst.prodMk continuous_snd)).sub
      (hA.comp (continuous_fst.snd.prodMk continuous_snd))).abs.mul continuous_const
  obtain ⟨D,hD,he⟩ := joint_on_compact (time d) isCompact_Icc
    (ae_restrict_mem measurableSet_Icc) hd
  refine ⟨⟨D,hD⟩,?_,?_⟩
  · intro k
    apply Lp.ext
    filter_upwards [he (k,k),Lp.coeFn_zero ℝ 2 (time d)] with t ht ht'
    exact ht.trans ((by simp : |A k t - A k t| * B = (0:ℝ)).trans ht'.symm)
  intro k p
  filter_upwards [he (k,p)] with t ht
  filter_upwards [hy,Lp.coeFn_smul (A k t) Y,Lp.coeFn_smul (A p t) Y] with x hx h₁ h₂
  change ‖_ - _‖ ≤ D (k,p) t
  rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,← sub_smul,norm_smul,ht]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

end SingleControl.JointWall
