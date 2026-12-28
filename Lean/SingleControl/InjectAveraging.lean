module
public import SingleControl.InjectChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realizing the same packet selector by one spatial update -/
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


variable {a : Fin (n+1) → ℝ → ℝ} {C : ℝ} {dom : Domain Ω Γ} {U : Set (Plane → Plane)}

theorem Choice.average [IsFiniteMeasure (volume.restrict Ω)]
    (h' : Choice dom ψ a D w h A B C R ε r q) (hv : ‖v‖ ≤ R)
    (hy : ⇑y =ᵐ[μ] combine w v) (hx : ‖x‖ ≤ min 1 (ε/2)) {F : Reset.Drive Ω d} (hf : F ∈ D) :
    ∃ z, Realized dom ψ a d r (command Ω A h q v) x F z ∧
      ‖h'.selector.operator (z (r^2))-y‖ < ε := by
  obtain ⟨z,hz,he⟩ := h'.endpoint v hv hx F hf
  exact ⟨z,hz,(h'.selector.error v hy).trans_lt he⟩

theorem Choice.motion (h' : Choice dom ψ a D w h A B C R ε r q)
    (hi : id ∈ U) (hm : ∀ f ∈ U, ∀ g ∈ U, f ∘ g ∈ U)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Grid.Tiling μ U ε)) (he : 0 < ε) :
    ∃ f ∈ U, ∃ hf : MeasurePreserving f μ μ, ∀ v : Fin (n+1) → ℝ, ‖v‖ ≤ R →
      ∀ y : Scalar Ω, (⇑y =ᵐ[μ] combine w v) →
      ∀ {x : Scalar Ω}, ‖x‖ ≤ min 1 (ε/2) → ∀ F ∈ D,
      ∃ z, Realized dom ψ a d r (command Ω A h q v) x F z ∧
        ∀ x' : Scalar Ω, ‖x'-z (r^2)‖ ≤ ε →
        ‖val Ω (reconstruction dom.curl_bijective (Grid.rearrange hf x'-y))‖ <
          (2*factor dom + 1)*ε := by
  obtain ⟨f,hf,hp,ht⟩ := h'.selector.motion dom hi hm ha R he
  refine ⟨f,hf,hp,?_⟩
  intro v hv y hy x hx F hF
  obtain ⟨z,hz,he⟩ := h'.endpoint v hv hx F hF
  refine ⟨z,hz,?_⟩
  intro x' hx'
  have hh := (norm_sub_le_norm_sub_add_norm_sub x' (z (r^2))
    (weighted q (command Ω A h q v))).trans (add_le_add hx' he.le)
  have hb := mul_le_mul_of_nonneg_left hh (factor_nonneg dom)
  exact (ht v hv y hy x').trans_le (by linarith only [hb])

theorem Choice.amplitudes (h' : Choice dom ψ a D w h A B C R ε r q)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hs : ∀ j, tsupport (a j) ⊆ Ioo 0 1) :
    let α := fun v => signal r (train a (command Ω A h q v))
    (∀ t, Continuous fun v => α v t) ∧
    (∀ v, ContDiff ℝ ∞ (α v) ∧ tsupport (α v) ⊆ Ioo 0 (r^2)) ∧
    (∀ v, ‖v‖ ≤ R → ∀ t ∈ Icc 0 (r^2), |∫ s in (0:ℝ)..t, α v s| ≤ B*r) :=
  ⟨fun t => (train_continuous r t a).comp (command_continuous A h q),
    fun v => ⟨signal_smooth (train_smooth ha (command Ω A h q v)) _,
      signal_support h'.pos (train_support hs _)⟩,h'.primitive⟩

/-- If the physical uncut asymptotics hold for the smooth pulse windows,
all choices after those asymptotics work with a fixed list of ages. -/
theorem age_averaging (dom : Domain Ω Γ) (hψ : ContDiff ℝ ∞ ψ)
    {s k : Fin (n+1) → ℝ} {m : ℝ} (hs : ∀ j, s j ∈ Ioo (0:ℝ) 1)
    (hsep : Function.Injective s) (hk : ∀ j, 0 < k j) (hm : m ≠ 0)
    {V : Fin (n+1) → Set ℝ} (hu : ∀ j, V j ∈ 𝓝 (s j))
    (hw : Centered μ A w) (hw' : Tests w M) (hM : 0 ≤ M)
    {ρ : Plane → ℝ} (hρ : Measurable ρ)
    (hl : ∀ j, (∀ i, tsupport (pulse j (s i)) ⊆ Ioo 0 1) →
      MomentLimit Ω ψ ρ (fun i => pulse j (s i)) (smoothMoments j s k m))
    (hd : 0 < d) (hc : IsCompact D) (R : ℝ) (he : 0 < ε) :
    ∃ j : ℕ, (∀ i, tsupport (pulse j (s i)) ⊆ V i ∩ Ioo 0 1) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ h q, Choice dom ψ (fun i => pulse j (s i)) D w h A B C R ε r q := by
  obtain ⟨j,hj,h⟩ := smooth_choice hs hsep hk hm hu
  have hs' (i) := (h i).2.2.1.trans inter_subset_right
  exact ⟨j,fun i => (h i).2.2.1,choose_injection dom hψ (fun i => (h i).1) hs'
    hw hw' hM hρ hj (hl j hs') hd hc R he⟩

end SingleControl.Injection
