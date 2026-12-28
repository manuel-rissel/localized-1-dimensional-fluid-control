module
public import SingleControl.UniformReturnStable
public import SingleControl.JointWallBounded

/-! Uniform compactness for positive durations bounded away from zero.
Only a norm bound, never compactness of the external forces, is used. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {F : ℝ → H Ω} {x y : Solenoidal Ω} {d : ℝ}

def delayed (dom : Domain Ω Γ) (l d M C : ℝ) :=
  ((M^2 + l⁻¹ * Reset.curlConstant dom ^ 2 * C) / l) / d + l⁻¹ * C

theorem delayed_end (dom : Domain Ω Γ) (hl : 0 < l) (hn : l ≤ ν)
    (hd : 0 < d) (hda : d ≤ b-a) (hab : Window T a b)
    (hf : MemLp F 2 τ) (hc : (∫ t in (0:ℝ)..T, ‖F t‖^2) ≤ C)
    (hx : ‖x‖ ≤ M) (he : End ν a b F x y) :
    ∃ z : Scalar Ω, ‖z‖^2 ≤ delayed dom l d M C ∧ Reset.recover dom z = y := by
  obtain ⟨p,hp⟩ := he
  have hν := hl.trans_le hn
  have ht := sub_pos.mpr hab.2.1
  have hs := shift_force hab.1 hab.2.1.le hab.2.2 hf
  obtain ⟨r⟩ := p.positive dom (dom.strong_evolution hν) hs (right_mem_Ioc.mpr ht)
  obtain ⟨v,hv⟩ := r.strong (b-a) (right_mem_Icc.mpr le_rfl)
  refine ⟨curl Ω v,?_,Subtype.ext ?_⟩
  · have hz := Reset.delayed_bound dom hν ht hs p v hv
    obtain ⟨h₁,h₂⟩ := part_cost hf hab
    have hg : Reset.cost (fun t => F (a+t)) 0 (b-a) ≤ C := by
      rw [Reset.cost,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
      exact h₁.le.trans (h₂.trans hc)
    have h₀ : 0 ≤ Reset.cost (fun t => F (a+t)) 0 (b-a) :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hi := one_div_le_one_div_of_le hl hn
    rw [one_div,one_div] at hi
    have hb := mul_le_mul (mul_le_mul_of_nonneg_right hi (sq_nonneg (Reset.curlConstant dom)))
      hg h₀ (by positivity)
    have hc' := h₀.trans hg
    apply hz.trans
    unfold delayed
    refine add_le_add ?_ (mul_le_mul hi hg h₀ (by positivity))
    exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity)
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) hb) hl hn) hd hda
  · change val Ω (reconstruction dom.curl_bijective (curl Ω v)) = y.val
    rw [reconstruction_curl,hv,hp]

theorem load_bound (w : ι → X Ω) (hu : Commands a b u) (M R T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ α : ℝ, |α| ≤ M → ∀ q : Parameters Ω l L R T,
      (∫ t in (0:ℝ)..T, ‖Multiple.drive q.F w (u α) t‖^2) ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-M) M ×ˢ Icc 0 T) (hu.load (fun i => val Ω (w i)) 0).continuousOn
  refine ⟨2 * (R^2 + T*B^2),fun α hα q => ?_⟩
  · refine (square_mass q.mem (drive_mem q w hu α) hT (C := B) ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add q.mass le_rfl) (by norm_num))
    intro t ht
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    simpa only [zero_add] using hB (α,t) ⟨abs_le.mp hα,ht⟩

end Bounded
end SingleControl.UniformReturn
