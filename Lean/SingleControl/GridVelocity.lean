module
public import SingleControl.DenseInputs
public import Boundary.Hodge

/-! # Approximation after velocity reconstruction -/
@[expose] public noncomputable section
namespace SingleControl.Grid
open MeasureTheory Set Filter LocalizedBoundary
open scoped Topology InnerProductSpace

variable {Ω : Set (ℝ × ℝ)} {Y F : Type} [MeasurableSpace Y] {ν : Measure Y}
    {r s : Y → ℝ × ℝ} {A : Set ((ℝ × ℝ) → (ℝ × ℝ))}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "μ" => volume.restrict Ω

/-- For an invertible volume-preserving map this is composition with its inverse. -/
def rearrange {f : ℝ × ℝ → ℝ × ℝ} (hf : MeasurePreserving f μ μ) :=
  transfer (MeasurePreserving.id μ) hf

theorem velocity_limit [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure ν] (ho : IsOpen Ω)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Tiling μ A ε))
    (K : Vorticity Ω →L[ℝ] F) (hK : IsCompactOperator K) :
    ∃ f : ℕ → (ℝ × ℝ) → (ℝ × ℝ), (∀ n, f n ∈ A) ∧
      ∃ hp : ∀ n, MeasurePreserving (f n) μ μ, ∀ C : Set (Vorticity Ω), IsCompact C →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ C,
        ‖K (rearrange (hp n) x - transfer hr hs x)‖ < ε := by
  obtain ⟨f,hf,h⟩ := weak_limit hi hm hr hs ha
  let hp (n : ℕ) := (hf n).2
  let S (n : ℕ) := rearrange (hp n)
  have hb (n) : ‖S n‖ ≤ 1 := transfer_norm _ _
  refine ⟨f,fun n => (hf n).1,hp,fun C hC ε he =>
    dense_inputs ho (transfer_norm _ _) hb ?_ hC he⟩
  intro u
  have hn (n) : ‖S n u.val‖ ≤ ‖u.val‖ :=
    ((S n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb n))
  apply compact_reconstruction K hK hn
  refine dense_test_limit hn (testFunctional_dense ho) ?_
  rintro _ ⟨v,rfl⟩
  obtain ⟨H,hH⟩ := u.property
  obtain ⟨G,hG⟩ := v.property
  obtain ⟨C₁,h₁⟩ := trial_of_rep hH
  obtain ⟨C₂,h₂⟩ := trial_of_rep hG
  let M := max 0 (max C₁ C₂)
  have h' := h (show 0 ≤ M from le_max_left _ _)
    (h₁ M ((le_max_left _ _).trans (le_max_right _ _)))
    (h₂ M ((le_max_right _ _).trans (le_max_right _ _)))
  change Tendsto (fun n => ⟪v.val,transfer (MeasurePreserving.id μ) (hp n) u.val⟫_ℝ)
    atTop (𝓝 ⟪v.val,transfer hr hs u.val⟫_ℝ)
  simp only [pairing _ _ hH hG,id_eq]
  exact h'

theorem inverse_action {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hgf : ∀ᵐ x ∂μ, g (f x) = x) (u : Vorticity Ω) :
    rearrange hf u = pull hg u := by
  have he : pull (MeasurePreserving.id μ) u = pull hf (pull hg u) := by
    apply Lp.ext
    have h₁ := Lp.coeFn_compMeasurePreserving u (MeasurePreserving.id μ)
    have h₂ := Lp.coeFn_compMeasurePreserving (pull hg u) hf
    have h₃ : ⇑(pull hg u) ∘ f =ᵐ[μ] (⇑u ∘ g) ∘ f :=
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hg)
    refine h₁.trans (EventuallyEq.trans ?_ (h₂.trans h₃).symm)
    filter_upwards [hgf] with x hx
    simp [hx]
  apply ext_inner_left ℝ
  intro x
  rw [rearrange,transfer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,he]
  exact (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ f hf).inner_map_map x _

open LocalizedBoundary.Spatial

theorem approximate_velocity {Γ : Set Plane} [IsFiniteMeasure ν]
    (dom : Domain Ω Γ)
    (hi : id ∈ A) (hm : ∀ f ∈ A, ∀ g ∈ A, f ∘ g ∈ A)
    (hr : MeasurePreserving r ν μ) (hs : MeasurePreserving s ν μ)
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Tiling μ A ε))
    {C : Set (Vorticity Ω)} (hC : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ A, ∃ hf : MeasurePreserving f μ μ, ∀ x ∈ C,
      ‖val Ω (reconstruction dom.curl_bijective (rearrange hf x - transfer hr hs x))‖ < ε := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  obtain ⟨f,hf,hp,h⟩ := velocity_limit dom.isOpen hi hm hr hs ha _ dom.compact_velocity
  obtain ⟨n,hn⟩ := (h C hC ε he).exists
  exact ⟨f n,hf n,hp n,hn⟩

end SingleControl.Grid
