module
public import SingleControl.LastCutControl
public import SingleControl.IdealEndpointIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common strong tolerance at the start of a short free interval -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {Z : Plane → Plane} {A L b ν δ ε : ℝ}
  {ψ : Plane → ℝ} {F : ℝ → H Ω} {x : X Ω}


open Planar.ArcControl SingleControl.Cone.Rough
open scoped InnerProductSpace
variable {c : Arcs Ω Γ} {p : Densities c} {d : Chart Ω (frontier Ω)}
  {Y : H Ω} {K : ℝ}


open SingleControl.Reset
variable {f : Drive Ω b} {P : Set (Data Ω b)} {x₀ : Solenoidal Ω}
    {l : VelocityInterpolation Ω K} {u : V Ω b} {U : ℝ → H Ω}

variable {Q : Set (Scalar Ω)} {D : Set (Drive Ω b)} {ρ θ : ℝ}
    {m : OutwardLift p Y} {dom : Domain Ω Γ}


open SingleControl.Injection

theorem start_tolerance (he : 0 < ε) (hθ : 0 < θ) (R : ℝ)
    (B : Scalar Ω →L[ℝ] H Ω) :
    ∃ ρ > 0, ∀ z q : Scalar Ω, ‖q‖ ≤ R → ‖z-q‖ < ρ →
      ‖z‖^2 ≤ ‖q‖^2 + ε^2/16 ∧ ‖B (z-q)‖ ≤ θ/2 := by
  have hg : Continuous (fun r : ℝ => r*(2*R+r)) :=
    continuous_id.mul (continuous_const.add continuous_id)
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ := (hg.tendsto 0).comp h
  have h₂ := h.const_mul ‖B‖
  obtain ⟨ρ,hρ,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and ((h₁.eventually
    (gt_mem_nhds (by simp; positivity : (0:ℝ)*(2*R+0) < ε^2/16))).and
    (h₂.eventually (gt_mem_nhds (by rw [mul_zero]; positivity : ‖B‖*0 < θ/2))))).exists
  have hr : 0 < ρ := hρ
  refine ⟨ρ,hr,?_⟩
  intro z q hq hz
  refine ⟨?_,(B.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hz.le B.opNorm_nonneg).trans h₂.le)⟩
  have hs := (norm_le_norm_sub_add z q).trans (add_le_add hz.le le_rfl)
  change ρ*(2*R+ρ) < ε^2/16 at h₁
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2,h₁,
    mul_le_mul_of_nonneg_left hq hr.le]

theorem short_finish (dom : Domain Ω Γ) (hν : 0 < ν) (hb : 0 < b)
    (hc : IsCompact Q) (hD : IsCompact D) (he : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ q ∈ Q, ∀ F ∈ D, ∀ z : Scalar Ω, ‖z-q‖ < ρ →
      ∀ x, Gap ν r (fun t => F (b-r+t)) (recover dom z) x → ‖x-q‖ < ε := by
  obtain ⟨B,_,hB⟩ := weak_poisson_compact dom.isOpen dom.bounded
  obtain ⟨θ,hθ,hclose⟩ := compact_increment dom hB hc he
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨ρ,hρ,hstart⟩ := start_tolerance he hθ M B
  let R := M^2 + ε^2/8
  obtain ⟨C,hC,hflux⟩ := flux_control dom hν (by unfold R; positivity : 0 ≤ R)
  let g (s : ℝ) := s * (C * (s+R/ν+R*ν))
  have hg : Continuous g := continuous_id.mul (continuous_const.mul
    ((continuous_id.add continuous_const).add continuous_const))
  have hg' : g 0 < (θ/2)^2 := by simpa [g] using sq_pos_of_pos (half_pos hθ)
  have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, g s < (θ/2)^2 :=
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hg')
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ht,tail_small hν hb hD (by positivity : 0 < ε/4),self_mem_nhdsWithin]
    with r hr ht' hr'
  have hpos : 0 < r := hr'
  intro q hq F hF z hz x hx
  have hi := Planar.Interior.Passage.shift_force (sub_nonneg.mpr ht'.1.le) (sub_le_self _ hpos.le)
    le_rfl (Lp.memLp F)
  rw [sub_sub_cancel] at hi
  have hj : ν⁻¹ * cost (fun t => F (b-r+t)) 0 r ≤ ε^2/16 := by
    rw [cost_shift _ _ hpos.le,add_zero,sub_add_cancel,cost_eq (sub_le_self b hpos.le)]
    have hf := ht'.2 F hF
    rw [tail,mul_one] at hf
    exact hf.trans_eq (by ring)
  obtain ⟨p,hp⟩ := Gap.step dom hν hpos hi hx
  obtain ⟨h₁,h₂⟩ := hstart z q (hM q hq) hz
  have hbudget : ‖z‖^2 + ν⁻¹ * cost (fun t => F (b-r+t)) 0 r ≤ ‖q‖^2 + ε^2/8 := by
    linarith only [h₁,hj]
  have hbudget' := hbudget.trans
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM q hq) 2) le_rfl)
  have hq' := p.control dom hν hi (right_mem_Icc.mpr hpos.le)
  rw [hp] at hq'
  apply hclose q hq x (hq'.trans hbudget)
  have hh := p.deviation dom hν hpos hB hi hbudget' hC hflux (right_mem_Icc.mpr hpos.le)
  rw [hp,p.initial hpos] at hh
  have hu := le_of_sq_le_sq (hh.trans hr.le) (half_pos hθ).le
  rw [← sub_add_sub_cancel x z q,map_add]
  exact (norm_add_le _ _).trans ((add_le_add hu h₂).trans_eq (add_halves θ))

end SingleControl.Cut
