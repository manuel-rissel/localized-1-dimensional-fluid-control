module
public import Boundary.ModeRHS
public import Boundary.WeakModes
public import Boundary.StressLimit
public import Boundary.VelocityLady

/-!
# Forced evolution tested against all Dirichlet velocity modes

For every fixed positive viscosity the same prescribed square-integrable
force enters each equation, including in the limit. We construct a velocity
in the energy space, with the prescribed initial coefficients in the
integrated equations. Time regularity at the endpoints and the estimates
for controlled boundary data are separate questions.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter ModeSystem
open scoped Topology
variable {Ω Γ : Set Plane} {K ν T : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

set_option maxHeartbeats 1800000 in
theorem Domain.modal_limit (h : Domain Ω Γ) (m : DirichletModes Ω)
    (l : VelocityInterpolation Ω K) (x : H Ω) (F : Lp (H Ω) 2 τ)
    (s : ℕ → Finset m.ι) (hs : Tendsto s atTop atTop)
    (u : ℕ → Lp (X Ω) 2 τ) (hu : ForcedApproximation h m l ν x F s u)
    (hl : StrongVelocityLimit Ω u) :
    ∃ w, ModalVelocity h m l ν x F w ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => (val Ω).compLpL 2 τ (u (σ n))) atTop (𝓝 ((val Ω).compLpL 2 τ w)) := by
  obtain ⟨_,hb,he,hm⟩ := hu
  obtain ⟨σ,v,hσ,hv,_⟩ := hl
  obtain ⟨ρ,hρ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  let r := σ ∘ ρ
  have hr : StrictMono r := hσ.comp hρ
  have hv' : Tendsto (fun n => (val Ω).compLpL 2 τ (u (r n))) atTop (𝓝 v) :=
    hv.comp hρ.tendsto_atTop
  obtain ⟨w,U,hU,hw,hc,hL⟩ := h.weak_modes (u ∘ r) (fun n => hb (r n)) v hv'
  subst v
  have hw' := value_bound_limit (u ∘ r) w (fun n => he (r n)) ha
  have hstress := fun j => l.stress_limit j (u ∘ r) w (fun n => he (r n)) hw'
    (fun n => hb (r n)) hv'
  refine ⟨w,⟨hc,hw',fun i => ?_⟩,r,hr,hv'⟩
  have hi : ∀ᶠ n in atTop, i ∈ (s ∘ r) n := by
    filter_upwards [(hs.comp hr.tendsto_atTop).eventually (eventually_ge_atTop ({i} : Finset m.ι))]
      with n hn using hn (Finset.mem_singleton_self i)
  exact h.pass_mode m l ν x F (s ∘ r) (u ∘ r) (fun n => he (r n))
    (fun n => hm (r n)) w hw' ha U hU i hi
    (h.mode_rhs_limit m l ν F (u ∘ r) w _ hw' U hU hL hstress i)

set_option maxHeartbeats 1800000 in
/-- The mode family and its exhaustion can be fixed before the data. -/
theorem Domain.forced_modes (h : Domain Ω Γ) (m : DirichletModes Ω)
    (s : ℕ → Finset m.ι) (hs : Tendsto s atTop atTop) (hT : 0 ≤ T) (hν : 0 < ν)
    (x : H Ω) (F : Lp (H Ω) 2 τ) :
    ∃ (K : ℝ) (l : VelocityInterpolation Ω K) (u : ℕ → Lp (X Ω) 2 τ) (w : Lp (X Ω) 2 τ),
      ForcedApproximation h m l ν x F s u ∧ StrongVelocityLimit Ω u ∧
      ModalVelocity h m l ν x F w ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n => (val Ω).compLpL 2 τ (u (σ n))) atTop (𝓝 ((val Ω).compLpL 2 τ w)) := by
  obtain ⟨K,⟨l⟩⟩ := h.velocity_interpolation
  obtain ⟨u,hu,hv⟩ := h.forced_sequence m l hT hν x F s
    (fun n => h.mode_system m l (h.skew_transport l) hν (s n))
  obtain ⟨w,hw,hl⟩ := h.modal_limit m l x F s hs u hu hv
  exact ⟨K,l,u,w,hu,hv,hw,hl⟩

theorem Domain.exists_modal_velocity (h : Domain Ω Γ) (hT : 0 < T) (hν : 0 < ν)
    (x : H Ω) (_hx : x ∈ Solenoidal Ω) (F : ℝ → H Ω) (hf : MemLp F 2 τ) :
    ∃ (m : DirichletModes Ω) (K : ℝ) (l : VelocityInterpolation Ω K)
      (w : Lp (X Ω) 2 τ), ModalVelocity h m l ν x (hf.toLp F) w := by
  obtain ⟨m⟩ := dirichlet_modes h.isOpen h.bounded
  have : Countable m.ι := m.countable
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset m.ι)
  obtain ⟨K,l,_,w,_,_,hw,_⟩ := h.forced_modes m s hs hT.le hν x (hf.toLp F)
  exact ⟨m,K,l,w,hw⟩

end LocalizedBoundary
