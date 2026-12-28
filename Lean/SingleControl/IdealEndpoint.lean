module
public import SingleControl.IdealEndpointPlan
public import SingleControl.ResetCouplingExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Robust simultaneous steering by the auxiliary controls -/
@[expose] public noncomputable section
namespace SingleControl.Injection
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Reset
open scoped Topology InnerProductSpace ContDiff
set_option maxHeartbeats 570000

variable {Ω Γ : Set Plane} {a b d r T s t η θ ε ζ R C M : ℝ}
  {ψ : Plane → ℝ} {x q : Scalar Ω} {F G : ℝ → H Ω}
  {D : Set (Drive Ω T)} {P : Set (Data Ω T)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {L : E →ₗ[ℝ] Scalar Ω} {dom : Domain Ω Γ}


variable {p : Data Ω T} {y : E} {u : Plan dom ψ P W L a η ε}

theorem recover_dist (dom : Domain Ω Γ) (x q : Scalar Ω) :
    ‖recover dom x - recover dom q‖ =
    ‖val Ω (reconstruction dom.curl_bijective (x-q))‖ := by
  rw [map_sub,map_sub]
  rfl

def Plan.wall (u : Plan dom ψ P W L a η ε) (p : Data Ω T) (y : E) (x : Scalar Ω)
    (z : ℝ → Scalar Ω) : Prop :=
  ∃ G, Vorticity dom (u.r^2) x (fun t => p.2 (u.b-u.r^2+t))
    (fun t v => u.aux.α y t*ψ v) z G

def Plan.update (u : Plan dom ψ P W L a η ε) (x : Scalar Ω) :=
  recover dom (Grid.pull u.aux.area x)

def Plan.last (u : Plan dom ψ P W L a η ε) (p : Data Ω T)
    (s : ℝ) (v : Solenoidal Ω) (q : Scalar Ω) : Prop :=
  Gap 1 (T-u.b-s) (fun t => p.2 (u.b+(s+t))) v q

/-- The positive-time update may consume time before the last free gap.
The conclusion is uniform over all realizations within the margins. -/
theorem Plan.robust (u : Plan dom ψ P W L a η ε) (hp : p ∈ P) (hy : y ∈ W)
    (hx : u.aux.pre.ends p x) :
    ∃ z, u.wall p y x z ∧ ∀ x' : Scalar Ω, ‖x'-z (u.r^2)‖ ≤ u.aux.θ →
      ∀ v : Solenoidal Ω, ‖v-u.update x'‖ < u.ζ/2 → ∀ s ∈ Ico 0 u.ζ,
        (∃ q, u.last p s v q) ∧ ∀ q, u.last p s v q →
          ‖reconstruction dom.curl_bijective q - reconstruction dom.curl_bijective (L y)‖ < ε := by
  obtain ⟨z,G,hz,h⟩ := u.aux.trace p hp y hy x hx
  refine ⟨z,⟨G,hz⟩,?_⟩
  intro x' hx' v hv s hs
  have h₁ : ‖u.update x' - recover dom (L y)‖ < u.ζ/2 := by
    rw [Plan.update,recover_dist]
    exact h x' hx'
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub v (u.update x') _).trans_lt
    ((add_lt_add hv h₁).trans_eq (add_halves u.ζ))
  obtain ⟨hu,hq⟩ := u.finish p hp y hy v h₂ s hs
  exact ⟨hu,fun _ h' => curlTolerance_bound dom (hq _ h')⟩

/-- An auxiliary endpoint uses the wall trace without error, the
instantaneous Hamiltonian map, and free evolution up to T. -/
def Plan.ideal (u : Plan dom ψ P W L a η ε) (p : Data Ω T) (y : E) (v : X Ω) : Prop :=
  ∃ x, u.aux.pre.exact p x ∧ ∃ z, u.wall p y x z ∧
    ∃ q, u.last p 0 (u.update (z (u.r^2))) q ∧ v = reconstruction dom.curl_bijective q

theorem Plan.endpoint (u : Plan dom ψ P W L a η ε) (hp : p ∈ P) (hy : y ∈ W) :
    ∃ v, u.ideal p y v ∧ ‖v-reconstruction dom.curl_bijective (L y)‖ < ε := by
  obtain ⟨Z,hZ⟩ := u.aux.pre.continuous
  obtain ⟨z,hz,h⟩ := u.robust hp hy (Preparation.exact_ends (hZ p))
  obtain ⟨⟨q,hq⟩,he⟩ := h (z (u.r^2)) (by simpa using u.aux.tolerance.le)
    (u.update (z (u.r^2))) (by simpa using half_pos u.margin.1) 0 ⟨le_rfl,u.margin.1⟩
  exact ⟨_,⟨_,hZ p,z,hz,q,hq,rfl⟩,he q hq⟩

end SingleControl.Injection
