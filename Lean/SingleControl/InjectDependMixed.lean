module
public import SingleControl.InjectDependLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed norms for every solution of the prescribed trace equation -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) S)
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


theorem Vorticity.mixed (h : Vorticity dom S x F (fun t y => a t*ψ y) z G)
    (ha : ContinuousOn a (Icc 0 S)) (hq : MemLp ⇑L.q 4 μ) :
    ∃ B, Mixed S B z := by
  let p (t : ℝ) := z t - a t • L.q
  let D (t : ℝ) := G t - a t • L.D
  have hp : ContinuousOn p (Icc 0 S) := h.continuous.sub (ha.smul continuousOn_const)
  have hd : MemLp D 2 τ := h.dissipation.sub (compact_mem (ha.smul continuousOn_const))
  have hg : ∀ᵐ t ∂τ, DirichletGraph (p t) (D t) :=
    h.gradient.mono fun t ht => trace_difference ht (L.trace.smul (a t))
  have hv (t) : MemLp ⇑(a t • L.q) 4 μ :=
    (hq.const_smul (a t)).ae_eq (Lp.coeFn_smul _ _).symm
  have he (t) : p t + a t • L.q = z t := sub_add_cancel _ _
  have hz : ∀ᵐ t ∂τ, MemLp ⇑(z t) 4 μ := by
    filter_upwards [hg] with t ht
    rw [← he t]
    exact (ht.memLp.add (hv t)).ae_eq (Lp.coeFn_add _ _).symm
  have hm : AEStronglyMeasurable z τ := h.continuous.aestronglyMeasurable measurableSet_Icc
  refine ⟨_,hm,hz,?_,le_rfl⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hi : Integrable (fun t => scalarFour (p t)^2) τ :=
    (scalar_four_memLp (B := M^2) (hp.aestronglyMeasurable measurableSet_Icc) hd hg
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht =>
        pow_le_pow_left₀ (norm_nonneg _) (hM t ht) _)).integrable (by norm_num)
  have hj : Integrable (fun t => (|a t| * scalarFour L.q)^2) τ :=
    ((ha.abs.mul continuousOn_const).pow 2).integrableOn_compact isCompact_Icc
  refine ((hi.add hj).const_mul 2).mono' ((scalarFour_aestronglyMeasurable hm).pow 2) ?_
  filter_upwards [hg] with t ht
  have hh := four_add ht.memLp (hv t)
  rw [he,four_scale] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply]
  have h₀ : 0 ≤ scalarFour (z t) := ENNReal.toReal_nonneg
  exact (pow_le_pow_left₀ h₀ hh 2).trans
    (by nlinarith only [sq_nonneg (scalarFour (p t) - |a t| * scalarFour L.q)])

end SingleControl.Injection
