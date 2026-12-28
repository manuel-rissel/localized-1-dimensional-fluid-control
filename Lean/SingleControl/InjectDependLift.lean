module
public import SingleControl.InjectTrace
public import Boundary.TransportStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting a difference of wall traces with a fixed profile -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {dom : Domain Ω Γ} {a b e : ℝ → ℝ}
  {u v : Scalar Ω} {V Dg : H Ω} {L : Lift Ω ψ} {Y : ℝ → H Ω} {δ : ℝ}


theorem fixed_lift (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ L : Lift Ω ψ, MemLp ⇑L.q 4 (volume.restrict Ω) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  let p := continuous_mem dom hψ.continuous
  let g := continuous_mem dom (continuous_gradient hψ)
  obtain ⟨B,_,hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨_,hp⟩ := hB (p.toLp ψ)
  have ht : LiftGraph (p.toLp ψ) (g.toLp _) ψ := by
    refine ⟨hψ,0,0,⟨fun _ => 0,tendsto_const_nhds,by simp⟩,?_,?_⟩
    · filter_upwards [p.coeFn_toLp,Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hx,hz,Pi.zero_apply,zero_add]
    · filter_upwards [g.coeFn_toLp,Lp.coeFn_zero Vec 2 μ] with x hx hz
      rw [hx,hz,Pi.zero_apply,zero_add]
  refine ⟨⟨_,_,_,ht,hp.equation⟩,?_⟩
  obtain ⟨M,hM⟩ := dom.bounded.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have h : MemLp ψ 4 μ := MemLp.of_bound hψ.continuous.aestronglyMeasurable M
    (ae_restrict_of_forall_mem dom.isOpen.measurableSet fun y hy => hM y (subset_closure hy))
  exact h.ae_eq p.coeFn_toLp.symm

theorem trace_difference (hu : LiftGraph u V ψ) (hv : LiftGraph v Dg ψ) :
    DirichletGraph (u-v) (V-Dg) := by
  obtain ⟨_,p,G,hp,h₁,h₂⟩ := hu
  obtain ⟨_,q,H,hq,h₃,h₄⟩ := hv
  have he : u-v = p-q := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub u v,Lp.coeFn_sub p q,h₁,h₃] with x hu hv h₁ h₃
    rw [hu,hv,Pi.sub_apply,Pi.sub_apply,h₁,h₃]
    abel
  have hd : V-Dg = G-H := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub V Dg,Lp.coeFn_sub G H,h₂,h₄] with x hu hv h₂ h₄
    rw [hu,hv,Pi.sub_apply,Pi.sub_apply,h₂,h₄]
    abel
  rw [he,hd]
  exact hp.sub hq

theorem four_add (hu : MemLp ⇑u 4 μ) (hv : MemLp ⇑v 4 μ) :
    scalarFour (u+v) ≤ scalarFour u + scalarFour v := by
  unfold scalarFour
  rw [eLpNorm_congr_ae (Lp.coeFn_add u v)]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hu.eLpNorm_ne_top,hv.eLpNorm_ne_top⟩) (eLpNorm_add_le (by norm_num))).trans_eq
      (ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top)

theorem four_scale (u : Scalar Ω) (c : ℝ) :
    scalarFour (c • u) = |c| * scalarFour u := by
  rw [scalarFour,scalarFour,eLpNorm_congr_ae (Lp.coeFn_smul c u),eLpNorm_const_smul,
    ENNReal.toReal_mul]
  simp

end SingleControl.Injection
