module
public import SingleControl.Tiling

/-! # Approximation by compactly supported Hamiltonian motions

This is the spatial assertion of the averaging lemma. Both the averaging
operator and the composition with the inverse are identified on L².
-/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open MeasureTheory Set Filter LocalizedBoundary LocalizedBoundary.Spatial Grid

variable {Ω Γ : Set Plane} {k : Plane → Plane → ℝ}
local notation "μ" => volume.restrict Ω

theorem closed_under_composition : ∀ f ∈ motions Ω, ∀ g ∈ motions Ω, f ∘ g ∈ motions Ω :=
  fun _ hf _ hg => Allowed.comp hf hg

theorem averaging (dom : Domain Ω Γ) (hk : Kernel μ k) :
    ∃ M : Vorticity Ω →L[ℝ] Vorticity Ω, ‖M‖ ≤ 1 ∧
      (∀ u : Vorticity Ω, ⇑(M u) =ᵐ[μ] fun x => ∫ y, k x y * u y ∂μ) ∧
      ∀ C : Set (Vorticity Ω), IsCompact C → ∀ ε : ℝ, 0 < ε →
        ∃ f ∈ motions Ω, ∃ g ∈ motions Ω, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          ∃ hg : MeasurePreserving g μ μ, ∀ u ∈ C,
            ‖val Ω (reconstruction dom.curl_bijective (pull hg u - M u))‖ < ε := by
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr dom.bounded.measure_lt_top.ne
  refine ⟨transfer hk.source hk.target,transfer_norm _ _,hk.formula,?_⟩
  intro C hC ε he
  obtain ⟨f,hf,hp,h⟩ := average_motion dom hk (A := motions Ω)
    Allowed.identity closed_under_composition (Lattice.tiling dom) hC he
  obtain ⟨g,hg,hl,hr⟩ := Allowed.inverse hf
  refine ⟨f,hf,g,hg,hl,hr,hg.area dom,fun u hu => ?_⟩
  rw [← inverse_action hp (hg.area dom) (Eventually.of_forall hl)]
  exact h u hu _ (hk.formula u)

end SingleControl.Hamilton
