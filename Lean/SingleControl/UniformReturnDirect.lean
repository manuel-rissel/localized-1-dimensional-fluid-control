module
public import SingleControl.UniformReturnPulse

/-! Direct pulses and uniform convergence of the free flow at the diagonal. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {D : Data Ω} {B : Set (Solenoidal Ω)} {ε : ℝ} {d : ι → ℝ}

theorem small_rate (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ A R C : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      0 < t → t < δ →
      Real.sqrt (Real.exp (1 + t*A) * (η^2 + t * (2 * (R^2 + t*C^2)))) + η < ε := by
  let η := ε / (Real.sqrt (Real.exp 1) + 2)
  have hn : 0 < η := by unfold η; positivity
  refine ⟨η,hn,fun A R C => ?_⟩
  let f := fun t : ℝ =>
    Real.sqrt (Real.exp (1 + t*A) * (η^2 + t * (2 * (R^2 + t*C^2)))) + η
  have hf : Continuous f := by unfold f; fun_prop
  have he : f 0 < ε := by
    simp only [f,zero_mul,add_zero,Real.sqrt_mul (Real.exp_pos _).le,
      Real.sqrt_sq hn.le]
    have hh : η * (Real.sqrt (Real.exp 1) + 2) = ε :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.eventually (gt_mem_nhds he))
  refine ⟨δ,hδ,fun t ht htd => hd ?_⟩
  rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]

theorem direct (dom : Domain Ω Γ) (hl : 0 < l)
    (hD : D ∈ valid dom) (hd : curlVelocity dom D.1 = ∑ i, d i • val Ω (w i))
    (hB : IsCompact B) (_hM : 0 < M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ → ∀ g, Ramp a b g →
      ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T, ∀ x ∈ B, ∀ y,
      End q.ν a b (Multiple.drive q.F w (stroke d g α)) x y →
      dist y (x + α • energy Ω (state dom D)) < ε := by
  obtain ⟨K,⟨k⟩⟩ := dom.velocity_interpolation
  obtain ⟨η,hη,hr⟩ := small_rate hε
  obtain ⟨A,hA,hv,ha⟩ := test_net dom hB hη
  obtain ⟨C,_,hc⟩ := test_bounds dom hA D l L M
  obtain ⟨δ,hδ,h⟩ := hr (4*K^2/l*C^2) R C
  refine ⟨δ,hδ,fun a b hab hδ' g hg α hα q x hx y hy => ?_⟩
  obtain ⟨Q,hQ,hx'⟩ := ha x hx
  have hb (t : ℝ) : |α * g (a+t)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg α) (hg.bound _)).trans hα
  have he := pulse_error dom k hl hab hg (hv hQ) hD hd q
    (fun t => hc Q hQ _ (hb t) q.ν q.band) hy
  have hp := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ dist_nonneg hx'.le 2) le_rfl) (Real.exp_pos _).le)
  apply lt_of_le_of_lt (dist_triangle _ (energy Ω (state dom Q) + α • energy Ω (state dom D)) _)
  apply lt_of_le_of_lt _ (h (b-a) (sub_pos.mpr hab.2.1) hδ')
  refine add_le_add (Real.le_sqrt_of_sq_le hp) ?_
  rw [dist_add_right,dist_comm]
  exact hx'.le

theorem short (dom : Domain Ω Γ) (hl : 0 < l)
    (B : Set (Solenoidal Ω)) (hB : IsCompact B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, Window T a b → b-a < δ →
      ∀ q : Parameters Ω l L R T, ∀ x ∈ B, dist (idle dom hl a b q x) x < ε := by
  have hd : curlVelocity dom (0 : Data Ω).1 =
      ∑ i : Fin 0, (0 : ℝ) • val Ω ((0 : Fin 0 → X Ω) i) := by
    change curlVelocity dom 0 = _
    simp
  obtain ⟨δ,hδ,h⟩ := direct (L := L) (R := R) (T := T) dom hl
    ((valid dom).zero_mem) (w := (0 : Fin 0 → X Ω)) (d := 0) hd hB zero_lt_one hε
  refine ⟨δ,hδ,fun a b hab he q x hx => ?_⟩
  obtain ⟨g,hg⟩ := ramp hab.2.1
  have hh := h a b hab he g hg 0 (by norm_num) q x hx (idle dom hl a b q x)
    ((idle_end dom hl hab q x).congr (by intro t _; simp [Multiple.drive]))
  simpa only [zero_smul,add_zero] using hh

end Bounded
end SingleControl.UniformReturn
