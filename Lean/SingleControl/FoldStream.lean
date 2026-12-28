module
public import SingleControl.FoldCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The additive constants of the normal stream -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Rigidity SingleControl.Separate SingleControl.Tied
open FlowAnalysis.PlanarHarmonic
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι}

local notation "Ψ" => Switched.Stream.ψ (normalStream dom p)

theorem jump (F : Family dom p ι) (i : ι) :
    ∃ a : ℝ, ∀ s ∈ Ioo F.a F.b, Ψ (c.ξ (F.e i*s+F.d i)) = F.e i * Ψ (c.ξ s) + a := by
  let J := Ψ ∘ c.ξ
  have hd (s) (hs : s ∈ Ioo 0 c.L) : HasDerivAt J (-p.u s) s := by
    rw [← (normal_spec dom p).derivative s hs]
    exact (((normalStream dom p).smooth.comp c.smooth).differentiable (by simp) s).hasDerivAt
  let w := fun s => J (F.e i*s+F.d i) - F.e i * J s
  have hw (s) (hs : s ∈ Ioo F.a F.b) : HasDerivAt w 0 s := by
    have h := ((hd _ (F.inside i _ hs)).comp s
      (((hasDerivAt_id' s).const_mul (F.e i)).add_const (F.d i))).sub
        ((hd s (base_inside F hs)).const_mul (F.e i))
    rw [F.f _ s hs,mul_one,mul_comm _ (F.e i),sub_self] at h
    exact h
  obtain ⟨a,ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s h => (hw s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hw s h).deriv)
  exact ⟨a,fun s h => sub_eq_iff_eq_add'.mp (ha s h)⟩

theorem Room.stream {Q : Placement F} (r : Room Q) :
    ∃ C : ι → ℝ, ∀ i x, x ∈ r.D → Ψ ((Q.S i).act x) = F.e i * Ψ x + C i := by
  choose C hC using jump F
  refine ⟨C,fun i => r.propagate i (normal_spec dom p).harmonic (hC i) ?_⟩
  intro s hs
  simpa only [Separate.Y,tangentialY,tangent_minus] using F.Y i s hs

end SingleControl.Fold

