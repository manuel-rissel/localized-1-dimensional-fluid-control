module
public import SingleControl.ChartInverse
import Mathlib.Tactic.FieldSimp

/-! # Generation of compactly supported Hamiltonians by harmonic brackets -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial LocalizedBoundary.HalfPlane
open Planar.Linearised.Wall.Sobolev Set SingleControl.Bracket
open scoped ContDiff

variable {Ω Γ E U : Set Plane} {p : Plane → ℝ} (q : Local Ω E)

theorem Local.nonzero (x : Plane) (hx : x ∈ closure Ω \ E) : weight q.c x ≠ 0 := by
  have h : fderiv ℝ q.c x one ≠ 0 := by
    intro he
    have he' : one = (0:Plane) := q.regular x hx (he.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst he')
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)

theorem Local.regular_coordinate (x : Plane) (hx : x ∈ closure Ω \ E) :
    Function.Injective (fderiv ℝ (coordinate q.c) x) := by
  have he : coordinate q.c = plane ∘ q.c := rfl
  rw [he,fderiv_comp _ (plane.differentiable _) (q.smooth.differentiable (by simp) _),
    plane.hasFDerivAt.fderiv]
  exact plane.injective.comp (q.regular _ hx)

theorem Local.represent (dom : Domain Ω Γ) (ho : IsOpen E)
    (hp : ContDiff ℝ 2 p) (hs : tsupport p ⊆ Ω) :
    ∃ f : Plane → ℝ, ContDiff ℝ 2 f ∧ (∀ x, f (x,0) = 0) ∧
      EqOn (pull (weight q.c) (coordinate q.c) f) p (closure Ω \ E) := by
  let K := closure Ω \ E
  let g := p / weight q.c
  have hi : InjOn (coordinate q.c) K := fun x hx y hy hxy =>
    q.injective hx hy (plane.injective hxy)
  have hg (x) (hx : x ∈ K) : ContDiffAt ℝ 2 g x :=
    hp.contDiffAt.div (q.weight_smooth.of_le (by simp)).contDiffAt (q.nonzero x hx)
  have hu : tsupport g ⊆ tsupport p := by
    apply closure_mono
    intro x hx
    exact fun h => hx (by simp [g,h])
  obtain ⟨f,hf,h0,he⟩ := extend_coordinates (q.coord_smooth.of_le (by simp))
    (dom.bounded.isCompact_closure.diff ho) hi q.regular_coordinate hg
    (fun x _ hx => q.positive x (hs (hu hx)))
  refine ⟨f,hf,h0,fun x hx => ?_⟩
  change weight q.c x * (f ∘ coordinate q.c) x = p x
  rw [he hx]
  exact mul_div_cancel₀ _ (q.nonzero x hx)

/-- No harmonic approximation hypothesis. The same patch works
for every compactly supported smooth Hamiltonian. -/
theorem generate (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hU : IsOpen U) (he : Disjoint U (frontier Ω ∩ E)) (hp : ContDiff ℝ 2 p) (hs : tsupport p ⊆ Ω) :
    ApproximatesOn (sources Ω E) U hU (closure Ω) (Extension.field p) := by
  intro D hD hsub δ hδ
  obtain ⟨ξ,hξ,hE⟩ := ha
  have hn : ξ ∈ E \ D := ⟨hE,fun h => disjoint_left.mp he (hsub h).1 ⟨hξ,hE⟩⟩
  obtain ⟨V,hV,hx,hc⟩ := normal_exists_closure_subset isClosed_singleton
    (ho.sdiff hD.isClosed) (singleton_subset_iff.mpr hn)
  obtain ⟨q⟩ := localize dom hV ⟨ξ,hξ,hx (mem_singleton _)⟩
  obtain ⟨f,hf,h0,hq⟩ := q.represent dom hV hp hs
  have hA : sources Ω V ⊆ sources Ω E := by
    rintro Z ⟨s,h₁,h₂,h₃⟩
    exact ⟨s,h₁,fun x hx hn => h₂ x hx fun hm => hn (hc (subset_closure hm)).1,h₃⟩
  obtain ⟨Z,hZ,hz⟩ := q.approximation dom hU hA hf h0 D hD hsub δ hδ
  refine ⟨Z,hZ,?_⟩
  have hu : UniqueDiffOn ℝ ((closure V)ᶜ ∩ closure Ω) := by
    rw [inter_comm]
    exact (unique_wall dom).inter isClosed_closure.isOpen_compl
  have hd : Differentiable ℝ (pull (weight q.c) (coordinate q.c) f) :=
    (q.weight_smooth.differentiable (by simp)).mul ((hf.differentiable (by norm_num)).comp
      (q.coord_smooth.differentiable (by simp)))
  have hh := same_derivative hu (fun x _ => hd x) (fun x _ => hp.differentiable (by norm_num) x)
    (fun x hx => hq (show x ∈ closure Ω \ V from ⟨hx.2,fun h => hx.1 (subset_closure h)⟩))
  intro x hx
  have hm : x ∈ (closure V)ᶜ ∩ closure Ω := ⟨fun h => (hc h).2 hx,(hsub hx).2⟩
  simpa only [Extension.field,hh hm] using hz x hx

end SingleControl.Chart
