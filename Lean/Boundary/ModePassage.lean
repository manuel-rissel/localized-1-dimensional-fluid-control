module
public import Boundary.ForcedSequence

/-!
# Passing an integrated modal equation to the limit

Every fixed test mode is retained eventually. A single subsequence of
the velocities converges for almost every time. The integrated forcing,
viscosity and transport pass to the limit along a refinement of this
subsequence.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter ModeSystem
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane} {K ν T E : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

def ModalVelocity (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω) (F : Lp (H Ω) 2 τ)
    (w : Lp (X Ω) 2 τ) : Prop :=
  ‖(curl Ω).compLpL 2 τ w‖ ≤ √((‖x‖^2/2 + loadNorm F * (‖x‖ + 2 * loadNorm F))/ν) ∧
  ∃ hw : ∀ᵐ t ∂τ, ‖val Ω (w t)‖ ≤ ‖x‖ + 2 * loadNorm F, ∀ i,
    ⇑(m.timeCoefficient i w) =ᵐ[τ] fun t => ⟪(m.velocity i).val,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i w hw r

theorem value_bound_limit {μ : Measure ℝ} (u : ℕ → Lp (X Ω) 2 μ) (w : Lp (X Ω) 2 μ)
    (he : ∀ n, ∀ᵐ t ∂μ, ‖val Ω (u n t)‖ ≤ E)
    (ha : ∀ᵐ t ∂μ, Tendsto (fun n => (val Ω).compLpL 2 μ (u n) t)
      atTop (𝓝 ((val Ω).compLpL 2 μ w t))) :
    ∀ᵐ t ∂μ, ‖val Ω (w t)‖ ≤ E := by
  filter_upwards [ha, ae_all_iff.mpr he, (val Ω).coeFn_compLpL w,
    ae_all_iff.mpr (fun n => (val Ω).coeFn_compLpL (u n))] with t ht hb hw hu
  rw [← hw]
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n => by rw [hu n]; exact hb n)

set_option maxHeartbeats 1200000 in
theorem Domain.pass_mode (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (ν : ℝ) (x : H Ω) (F : Lp (H Ω) 2 τ)
    (s : ℕ → Finset m.ι) (u : ℕ → Lp (X Ω) 2 τ)
    (he : ∀ n, ∀ᵐ t ∂τ, ‖val Ω (u n t)‖ ≤ E)
    (hm : h.GalerkinMomentum m l ν s x F u he)
    (w : Lp (X Ω) 2 τ) (hw : ∀ᵐ t ∂τ, ‖val Ω (w t)‖ ≤ E)
    (ha : ∀ᵐ t ∂τ, Tendsto (fun n => (val Ω).compLpL 2 τ (u n) t)
      atTop (𝓝 ((val Ω).compLpL 2 τ w t)))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (i : m.ι) (hi : ∀ᶠ n in atTop, i ∈ s n)
    (hr : ∀ t ∈ Icc 0 T, Tendsto (fun n => ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i (u n) (he n) r)
      U (𝓝 (∫ r in (0:ℝ)..t, h.modalRHS m l ν F i w hw r))) :
    ⇑(m.timeCoefficient i w) =ᵐ[τ] fun t => ⟪(m.velocity i).val,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i w hw r := by
  let b := innerSL ℝ (m.velocity i).val
  have H (n : ℕ) : ∀ᵐ t ∂τ, i ∈ s n → m.timeCoefficient i (u n) t =
      ⟪(m.velocity i).val,x⟫_ℝ + ∫ r in (0:ℝ)..t, h.modalRHS m l ν F i (u n) (he n) r := by
    by_cases hi' : i ∈ s n
    · filter_upwards [(hm n i).1 hi'] with t ht _ using ht
    exact Eventually.of_forall fun _ h' => (hi' h').elim
  filter_upwards [ae_restrict_mem measurableSet_Icc,ha,ae_all_iff.mpr H,
    ae_all_iff.mpr (fun n => b.coeFn_compLpL ((val Ω).compLpL 2 τ (u n))),
    b.coeFn_compLpL ((val Ω).compLpL 2 τ w)] with t ht hav hq hu hv
  rw [DirichletModes.timeCoefficient,hv]
  apply tendsto_nhds_unique_of_eventuallyEq ((b.continuous.tendsto _).comp (hav.mono_left hU))
    ((hr t ht).const_add _)
  filter_upwards [hi.filter_mono hU] with n hn
  exact (hu n).symm.trans (hq n hn)

end LocalizedBoundary
