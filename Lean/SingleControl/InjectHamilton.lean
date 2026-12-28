module
public import SingleControl.InjectTrace
public import SingleControl.Hamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One trace and one Hamiltonian rearrangement for all the data -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter SingleControl.Ages LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 440000

variable {Ω Γ : Set Plane} {S M R K A B : ℝ} {x y : Scalar Ω}
  {F G J : ℝ → H Ω} {z w P : ℝ → Scalar Ω}
local notation "μ" => volume.restrict Ω

open scoped ContDiff
variable {r d ε : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ} {ψ : Plane → ℝ}
  {D : Set (Reset.Drive Ω d)}


variable {w h : Fin (n+1) → Plane → ℝ} {q : Fin (n+1) → Scalar Ω} {v : Fin (n+1) → ℝ}


variable {η ζ : ℝ}

/-- After injection a single prescribed rearrangement gives the requested
accuracy in the velocity norm, even with an error in the incoming and
outgoing vorticities. The update here is an instantaneous spatial map. -/
def Reaches (dom : Domain Ω Γ) (ψ : Plane → ℝ) (D : Set (Reset.Drive Ω d))
    (r θ ζ : ℝ) {g : Plane → Plane} (hg : MeasurePreserving g (volume.restrict Ω)
      (volume.restrict Ω)) (α : ℝ → ℝ) (y : Scalar Ω) : Prop :=
  ∀ {x : Scalar Ω}, ‖x‖ ≤ θ → ∀ F ∈ D, ∃ z G,
    Vorticity dom (r^2) x (fun t => F (d-r^2+t)) (fun t u => α t*ψ u) z G ∧
    ∀ x' : Scalar Ω, ‖x'-z (r^2)‖ ≤ θ →
      ‖val Ω (reconstruction dom.curl_bijective (Grid.pull hg x'-y))‖ < ζ

/-- A common family of smooth trace signals linear in the target coordinates.
The profile is any smooth function nonnegative and nonzero on the wall. -/
theorem hamiltonian_injection (dom : Domain Ω Γ)
    (hψ : ContDiff ℝ ∞ ψ) (hn : ∀ x ∈ frontier Ω, 0 ≤ ψ x)
    (hm : ∃ x ∈ frontier Ω, ψ x ≠ 0)
    (hw : Centered μ A w) (hw' : Tests w M) (hM : 0 ≤ M)
    (hd : 0 < d) (hc : IsCompact D) (R : ℝ) (he : 0 < η) (hz : 0 < ζ) :
    ∃ θ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r^2 < d ∧
      ∃ α : (Fin (n+1) → ℝ) →ₗ[ℝ] (ℝ → ℝ),
        (∀ v, ContDiff ℝ ∞ (α v) ∧ tsupport (α v) ⊆ Ioo 0 (r^2)) ∧
        (∀ v, ‖v‖ ≤ R → ∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, α v s| < η) ∧
        ∃ f ∈ Hamilton.motions Ω, ∃ g ∈ Hamilton.motions Ω,
          Function.LeftInverse g f ∧ Function.RightInverse g f ∧ ∃ hg : MeasurePreserving g μ μ,
          ∀ v, ‖v‖ ≤ R → ∀ y : Scalar Ω, (⇑y =ᵐ[μ] combine w v) →
            Reaches dom ψ D r θ ζ hg (α v) y := by
  have hp := factor_nonneg dom
  let ε := ζ/(2*factor dom+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨u,hu⟩ := depth_exists dom
  obtain ⟨a,ha,hs,B,hB,C,_,ht⟩ := geometric_injection dom hu hψ hn
    (flux_pos dom hu hψ hn hm).ne' hw hw' hM hd hc R hε
  refine ⟨min 1 (ε/2),by positivity,?_⟩
  have hsmall : 0 < η/(B+1) := by positivity
  filter_upwards [ht,Ioo_mem_nhdsGT hsmall] with r hr hr'
  obtain ⟨h,q,hchoice⟩ := hr
  have hb : B*r < η := by
    have hh := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hr'.2
    linarith [hr'.1]
  obtain ⟨f,hf,hp',hm'⟩ := hchoice.motion (U := Hamilton.motions Ω)
    Hamilton.Allowed.identity Hamilton.closed_under_composition (Lattice.tiling dom) hε
  obtain ⟨g,hg,hl,hr⟩ := Hamilton.Allowed.inverse hf
  refine ⟨hchoice.pos,hchoice.duration,signals a A r h q,(hchoice.amplitudes ha hs).2.1,
    fun v hv t ht => (hchoice.primitive v hv t ht).trans_lt hb,
    f,hf,g,hg,hl,hr,hg.area dom,?_⟩
  intro v hv y hy x hx F hF
  obtain ⟨z,hz',h'⟩ := hm' v hv y hy hx F hF
  obtain ⟨G,hG⟩ := hz'.trace hψ
  refine ⟨z,G,hG,?_⟩
  intro x' hx'
  rw [← Grid.inverse_action hp' (hg.area dom) (Eventually.of_forall hl)]
  refine (h' x' (hx'.trans ((min_le_right _ _).trans (half_le_self hε.le)))).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

end SingleControl.Injection
