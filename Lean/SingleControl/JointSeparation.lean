module
public import SingleControl.SignedRealization
public import SingleControl.JointExtension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Packet separation for a fixed finite list, including simultaneous realization -/
@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Planar.ArcControl LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.Reflection
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {I : Law p}

/-- Persistence is only tested for the given finite probe list. In particular,
the list need not yet decide the coincidences for all future probes. -/
theorem packet_separation (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z)
    {t : ℝ} {B : Inlet.Band p t} {i : Inlet.Fibre p t} {L : Finset (Probe I)} {l r : ℝ}
    (e : Persistent dom B L (Ioo l r)) (hw : ∀ s ∈ Ioo l r, B.signedWeight i I.φ s ≠ 0)
    (u : ℝ) (hu : u ∈ Ioo l r) :
    ∃ a b, u ∈ Ioo a b ∧ Ioo a b ⊆ Ioo l r ∧
      ∀ n : ℕ, ∀ ψ : Fin n → ℝ → ℝ,
        (∀ k, ContDiff ℝ ∞ (ψ k) ∧ tsupport (ψ k) ⊆ B.a i '' Ioo a b) →
        ∃ g : Fin n → ℝ → ℝ, (∀ k, Inlet.Trace c (g k)) ∧
          (∀ k, Copied B i I.φ (Separate.Y dom p) (V dom p) L a b (ψ k) (g k)) ∧
          AvailableList dom c Z I.φ g := by
  have he : interior (closure Ω) = Ω := Subset.antisymm (Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he
  subst Ω
  let : Live I B i (Ioo l r) := ⟨hw⟩
  obtain ⟨q⟩ := window_exists B isOpen_Ioo e.inside hu
  obtain ⟨P,f,E,δ,R,v₀,rfl,band,tube,a,hθ,hL⟩ := Signed.centered_data dom h hZ I.trace
  obtain ⟨a₀,b₀,h₀,hq,hplan⟩ := grid_plan tube v₀ a band hθ hL q e i
    (τ := Real.pi/4) (by positivity) (by linarith [Real.pi_pos])
  have hi := hq.trans q.sub
  have hstable : Stable dom B L i u a₀ b₀ :=
    ⟨hi.trans e.inside,h₀,fun j v hv => e.tied i j u hu v (hi hv)⟩
  refine ⟨a₀,b₀,h₀,hi,?_⟩
  intro n ψ hψ
  let g := fun k => copies dom B L i u (ψ k)
  have ht (k) : Inlet.Trace c (g k) := hstable.trace (hψ k).1 (hψ k).2
  refine ⟨g,ht,fun k => ⟨fun _ hv j => hstable.values (hψ k).2 j hv,fun _ => hstable.off (hψ k).2⟩,
    available_list_of_available hZ I.trace ht ?_⟩
  intro k
  exact CompactGrid.onGrid (Clocked.compact physical_clock) tube v₀ a band _ (ht k)
    (Cone.Inlet.trace_Lp (ht k)).coeFn_toLp (hplan _ (hψ k).1 (hψ k).2)

theorem joint_packets (dom : Domain Ω Γ) {Z : H Ω} (hZ : ProfileLift p Z) (I : Law p) :
    JointPackets dom p Z I.φ (Separate.Y dom p) (V (I := I) dom p) := by
  intro t B i L l r hs u hu
  obtain ⟨a,b,h₀,hi,h⟩ := single_with_trace dom hZ hs u hu
  refine ⟨a,b,h₀,hi,?_⟩
  intro n ψ g hψ hg
  have hp k := h _ _ (hψ k).1 (hψ k).2.1 (hψ k).2.2 (hg k)
  exact available_list_of_available hZ I.trace (fun k => (hp k).1) (fun k => (hp k).2)

theorem height (dom : Domain Ω Γ) {φ : ℝ → ℝ} (hφ : Inlet.Trace c φ)
    (ht : Inlet.HeightTest p φ) : LocalSaturation dom p φ ∧ Steering p φ := by
  obtain ⟨s,_,hn⟩ := ht.overlap
  let I : Law p := ⟨φ,hφ,s,left_ne_zero_of_mul hn⟩
  obtain ⟨Z,hZ⟩ := harmonic_lift dom p
  exact JointPackets.height (joint_packets dom hZ I) hZ hφ ht (Separate.Y_continuous dom p).continuousOn
    (fun k => (V_continuous dom p k).continuousOn)

end SingleControl.SignedRealization

