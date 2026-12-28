module
public import SingleControl.FrontTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniformity of the front tests in shrinking tubes -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition
open scoped ContDiff Topology

variable {K Ω Γ : Set Plane} {m a d F : Plane → ℝ} {Y : Extension.Flow K m} {ε : ℝ}

theorem factor_cont (ha : Continuous a) (hd : ContDiff ℝ ∞ d) : Continuous (factor a d) :=
  ha.mul ((continuous_gradient hd).norm.pow 2)

theorem Tests.wall_radius (ht : Tests Ω Y a d F ε)
    (dom : Domain Ω Γ) (ha : Continuous a) (hd : ContDiff ℝ ∞ d)
    (hw : ∀ x ∈ frontier Ω, d x = 0) (hf : Continuous F) :
    ∃ θ > 0, ∀ σ ∈ Ioo 0 θ, ∀ v : Plane, ‖v‖ < θ →
      ∀ x ∈ Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      nearby Y x s t σ v ∈ frontier Ω →
      |ψ t * F (nearby Y x s t σ v) - front a d profile (P s) σ x| < ε := by
  let z := fun p : Slot => nearby Y p.2.1 p.2.2.1 p.2.2.2 p.1.1 p.1.2.2
  let R := fun p : Slot => rate Y d p.2.1 p.2.2.1 p.2.2.2 p.1.2.1 p.1.2.2
  have hc : Continuous z := nearby_cont Y (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  have hr : Continuous R := rate_cont Y hd (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)
  let G := fun p : Slot => |ψ p.2.2.2 * F (z p) -
    factor a d p.2.1 * profile (P p.2.2.1 + R p)|
  have hg : Continuous G :=
    (((smooth.continuous.comp (by fun_prop)).mul (hf.comp hc)).sub
      (((factor_cont ha hd).comp (by fun_prop)).mul (profile_continuous.comp
        ((P_continuous.comp (by fun_prop)).add hr)))).abs
  let U := (z ⁻¹' frontier Ω)ᶜ ∪ {p | G p < ε}
  have ho : IsOpen U :=
    (isClosed_frontier.preimage hc).isOpen_compl.union (isOpen_lt hg continuous_const)
  have h₀ : ∀ x ∈ closure Ω, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (0,x,s,t) ∈ U := by
    intro x _ s hs t ht'
    by_cases hx : x ∈ frontier Ω
    · exact Or.inr (show G (0,x,s,t) < ε by
        simpa [G,R,z,nearby_zero] using ht.boundary x hx s hs t ht')
    exact Or.inl (show z (0,x,s,t) ∉ frontier Ω by simpa [z,nearby_zero])
  obtain ⟨θ,hθ,h⟩ := slot_radius dom ho h₀
  refine ⟨θ,hθ,?_⟩
  intro σ hσ v hv x hx s hs t ht' hy
  obtain ⟨r,hr',he⟩ := rate_slope Y hd x s t v hσ.1
  rw [hw _ hy] at he
  have hph : phase d (P s) σ x = P s + rate Y d x s t r v := by
    rw [phase,← div_eq_mul_inv]
    have h₁ := hσ.1
    field_simp
    linarith
  rw [front,hph]
  exact (h σ hσ r hr' v hv x hx s hs t ht').resolve_left (fun h' => h' hy)

end SingleControl.Reversal
