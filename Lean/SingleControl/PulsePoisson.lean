module

public import SingleControl.PulseQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The Dirichlet potential of a physical packet

An exponential comparison function in the collar and a small quadratic
perturbation on the whole compact region bound the potential pointwise by
a constant times the physical radius. Pairing with the packet therefore
costs only the radius even though the amplitude is of inverse radius size.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ ρ K : ℝ} {A E : Set Plane} {ψ p : Plane → ℝ} {f : Frame L}

namespace Tube
variable (T : Tube f A E δ)
include T

private lemma curvature :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ s, ∀ d ∈ Ioo 0 δ, f.gamma s d ≤ N := by
  obtain ⟨N,hN,he⟩ := f.bound_total T.depth
    (contDiff_const (c := (0 : Plane)) : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Plane => (0:Plane))) T.regular
  refine ⟨N,hN,fun s d hd => ?_⟩
  have hh := he s d ⟨hd.1.le,by linarith [hd.1,hd.2]⟩
  unfold Frame.total at hh
  exact (le_abs_self _).trans (by
    linarith [abs_nonneg (f.mu s d),abs_nonneg (f.beta s d),
      abs_nonneg (f.U (fun _ => 0) s d),abs_nonneg (f.V (fun _ => 0) s d),
      abs_nonneg (f.VD (fun _ => 0) s d)])

private lemma potential_upper {R N : ℝ}
    (hg : ∀ s, ∀ d ∈ Ioo 0 δ, f.gamma s d ≤ N)
    (hρ : ρ*N ≤ 1/2) (hR : ∀ x ∈ A, x.1^2 ≤ R)
    (hp : Envelope f A E δ ρ K p)
    (hψ : Twice A ψ) (hw : ∀ x ∈ frontier A, ψ x = 0)
    (he : ∀ x ∈ interior A, -|p x| ≤ laplace ψ x) {x : Plane} (hx : x ∈ A) :
    ψ x ≤ ((4*K/δ^2+1)*R + 2*(K+1))*ρ := by
  have hpos := hp.pos
  have hK := hp.nn
  let c := 4*K/δ^2+1
  have hc : 0 < c := by unfold c; positivity
  let u := fun d : ℝ => 2*(K+1)*ρ*(1-exp (-(d/ρ)))
  let v := fun d : ℝ => 2*(K+1)*exp (-(d/ρ))
  let w := fun d : ℝ => -(2*(K+1)*exp (-(d/ρ))/ρ)
  have hu (d : ℝ) : HasDerivAt u (v d) d := by
    have hh := (((hasDerivAt_id' d).div_const ρ).neg.exp.const_sub 1).const_mul (2*(K+1)*ρ)
    refine hh.congr_deriv ?_
    simp only [Pi.neg_apply,v]
    field_simp
  have hv (d : ℝ) : HasDerivAt v (w d) d := by
    refine (((hasDerivAt_id' d).div_const ρ).neg.exp.const_mul (2*(K+1))).congr_deriv ?_
    simp only [Pi.neg_apply,w]
    ring
  have hm : StrictMono u := by
    intro y z hy
    apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 2*(K+1)*ρ)
    exact sub_lt_sub_left (exp_lt_exp.mpr
      (neg_lt_neg (div_lt_div_of_pos_right hy hpos))) 1
  have hh : (ψ + polynomial (c*ρ)) x ≤ c*ρ*R + u δ := by
    refine T.elliptic_compare (hψ.add_poly _) ?_ ?_ hu hv (by simp [u]) hm ?_ x hx
    · intro y hy
      rw [Pi.add_apply,hw y hy,zero_add,polynomial]
      rw [T.compact.isClosed.frontier_eq] at hy
      exact mul_le_mul_of_nonneg_left (hR y hy.1) (by positivity)
    · intro y hy
      have hmem : y ∈ interior A := by rw [T.part]; exact Or.inr hy
      rw [hψ.laplace_add_poly hmem]
      have hh : |p y| ≤ c*ρ := by unfold c; linarith [hp.core_quadratic T.depth hy]
      linarith [he y hmem,mul_pos hc hpos]
    · intro s d hd
      have hy := T.inner s d ⟨hd.1,by linarith [hd.1,hd.2]⟩
      rw [hψ.laplace_add_poly hy]
      have h₁ : ρ*f.gamma s d ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left (hg s d hd) hpos.le).trans hρ
      have h₂ : w d + f.gamma s d * v d ≤ -(K*exp (-(d/ρ))/ρ) := by
        unfold w v
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (show 0 ≤ K+1 by positivity)
          (exp_pos (-(d/ρ))).le),exp_pos (-(d/ρ))]
      linarith [he _ hy,hp.collar s d (Ioo_subset_Icc_self hd),mul_pos hc hpos]
  have hp₀ : 0 ≤ polynomial (c*ρ) x := by unfold polynomial; positivity
  have hu' : u δ ≤ 2*(K+1)*ρ := mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (exp_pos _).le)
  rw [Pi.add_apply] at hh
  change ψ x ≤ (c*R+2*(K+1))*ρ
  linarith

/-- The potential bound is uniform in the packet and in the radius. -/
theorem potential (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p ψ : Plane → ℝ,
      Envelope f A E δ ρ K p → Twice A ψ → (∀ x ∈ frontier A, ψ x = 0) →
      (∀ x ∈ interior A, |laplace ψ x| ≤ |p x|) → ∀ x ∈ A, |ψ x| ≤ C*ρ := by
  obtain ⟨N,hN,hg⟩ := T.curvature
  obtain ⟨R,hR⟩ := T.compact.exists_bound_of_continuousOn
    (show Continuous (fun x : Plane => x.1^2) by fun_prop).continuousOn
  have hr : ∀ x ∈ A, x.1^2 ≤ |R| :=
    fun x hx => (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hR x hx :
      |x.1^2| ≤ R).trans (le_abs_self R))
  have ht : Tendsto (fun ρ : ℝ => ρ*N) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const N).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨(4*K/δ^2+1)*|R| + 2*(K+1),by positivity,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with ρ hρ
  intro p ψ hp hψ hw he x hx
  refine abs_le.mpr ⟨neg_le.mp ?_,T.potential_upper hg hρ.le hr hp hψ hw
    (fun y hy => (abs_le.mp (he _ hy)).1) hx⟩
  exact T.potential_upper hg hρ.le hr hp hψ.negate
    (fun y hy => by simp [hw y hy]) (fun y hy => by
      rw [laplace_neg,neg_le_neg_iff]
      exact (abs_le.mp (he y hy)).2) hx

end Tube
end SingleControl.Pulse.Cartesian
