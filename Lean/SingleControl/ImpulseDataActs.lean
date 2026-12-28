module
public import SingleControl.ImpulseDataCap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity represented by a sum of scalar multipliers -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.ImpulseGeneral
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff InnerProductSpace
variable {A E Γ Ω : Set Plane} {B J K T h γ δ t : ℝ}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
  {r : Raw dom Y V₀ T γ h B p l G P}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]


def Acts (M : Scalar Ω →L[ℝ] H Ω) (V : H Ω) : Prop :=
  ∀ u, ⇑(M u) =ᵐ[volume.restrict Ω] fun x => u x • V x

variable {M N : Scalar Ω →L[ℝ] H Ω} {V U : H Ω}

theorem Acts.add (h : Acts M V) (g : Acts N U) : Acts (M + N) (V + U) := by
  intro u
  rw [add_apply]
  filter_upwards [Lp.coeFn_add (M u) (N u),Lp.coeFn_add V U,h u,g u] with x ha hb hc hd
  rw [ha,hb,Pi.add_apply,Pi.add_apply,hc,hd,smul_add]

theorem Acts.scale (h : Acts M V) (d : ℝ) : Acts (d • M) (d • V) := by
  intro u
  rw [smul_apply]
  filter_upwards [Lp.coeFn_smul d (M u),Lp.coeFn_smul d V,h u] with x ha hb hc
  rw [ha,hb,Pi.smul_apply,Pi.smul_apply,hc,smul_comm]

theorem Acts.sum {M : η → Scalar Ω →L[ℝ] H Ω} {V : η → H Ω}
    (h : ∀ j, Acts (M j) (V j)) : Acts (∑ j, M j) (∑ j, V j) := by
  intro u
  rw [sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => M j u),Lp.coeFn_finsetSum
    Finset.univ V,ae_all_iff.mpr (fun j => h j u)] with x ha hb hc
  rw [ha,hb,Finset.sum_apply,Finset.sum_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => hc j

theorem weight_apply {D : Type} [AddCommMonoid D] [Module ℝ D]
    (c : Cells T h p) (w : κ × Fin m → ℝ) (M : D) (t : ℝ) :
    (∑ i, (c.interval i.1).indicator (fun _ => w i • M) t) = weight c w t • M := by
  rw [weight,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ht : t ∈ c.interval i.1 <;> simp [ht]

theorem op_eq (c : Cells T h p) (w : κ × Fin m → ℝ) (M : Scalar Ω →L[ℝ] H Ω)
    (t : ℝ) : c.op w M t = weight c w t • M :=
  weight_apply (D := Scalar Ω →L[ℝ] H Ω) c w M t

end SingleControl.ImpulseData

