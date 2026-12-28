module
public import SingleControl.SampleNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Strong convergence after an ideal cut, uniformly over compact data -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
open SingleControl.Reset

variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}

open SingleControl.Chart Metric

variable {C E H₀ : Set Plane} {η r L S ε : ℝ}
  {Q : Set (Scalar Ω)} {p w : Cut.Passage Ω} {back : Plane → Plane}

theorem Transports.estimate {ds : List (ℝ × ℝ)}
    (h : Transports G J P a ds C H₀ back r M M' N L η)
    (dom : Domain Ω Γ) (hη : 0 < η)
    (hw : w.active = p.active) (hb : EqOn w.back (back ∘ p.back) p.active)
    (hp : MapsTo p.back p.active (back ⁻¹' C))
    {F : Drive Ω T} (hf : F ∈ P) (hx : ‖x‖ ≤ N) (hz : Played G J (⇑F) a x ds z)
    {f : Plane → ℝ} (hy : ⇑y =ᵐ[volume.restrict Ω] f) (hs : Sample H₀ f M L) :
    ‖p.operator dom.isOpen z - w.operator dom.isOpen y‖ ≤ ‖x-y‖ + η + η * mass dom.bounded := by
  have hi := initial_track x y hs hy (E := thickening r C)
  have ht := (h F hf x hx).2 z hz f hs _ 0 le_rfl hi
  rw [zero_add] at ht
  exact ht.through dom hy hw hb hp hη.le

variable {G' J' : ℝ → RunLeg Ω}

theorem PairReady.strong (h : PairReady Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (hc : IsCompact C)
    (hp : ∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, Z.Φ t x ∉ E)
    (hS : 0 < S) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hQ : IsCompact Q) (hε : 0 < ε) (hι : 0 < ι)
    (hw : w.active = p.active) (hback : EqOn w.back (Z.Φ (-S) ∘ p.back) p.active)
    (hstay : MapsTo p.back p.active (Z.Φ (-S) ⁻¹' C)) (N : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < width S n ∧ width S n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
          (∃ z, Played (G' (width S n)) (J' (width S n)) (⇑F) a x ds z) ∧
          ∀ z, Played (G' (width S n)) (J' (width S n)) (⇑F) a x ds z →
            ∀ y ∈ Q, ‖p.operator dom.isOpen z - w.operator dom.isOpen y‖ < ‖x-y‖ + ε := by
  let η := ε/(4 + mass dom.bounded)
  have hm := mass_nonneg dom.bounded
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨H,hH,hi,M,hM,L,hs⟩ := sample_net dom hQ hη
  filter_upwards [h.transport dom hz he hwall hne hc hH hi hp hS hP ha hab hb
    hM N L hη hι zero_lt_one] with n hn
  obtain ⟨hn₁,hn₂,ds,hl,hv,hd,M',_,ht⟩ := hn
  refine ⟨hn₁,hn₂,ds,hl,hv,hd,?_⟩
  intro F hf x hx
  refine ⟨(ht F hf x hx).1,?_⟩
  intro z hz' y hy
  obtain ⟨v,f,hf',hs',hv'⟩ := hs y hy
  have ht' := ht.estimate dom hη hw hback hstay hf hx hz' hf' hs'
  have hw' : ‖w.operator dom.isOpen v - w.operator dom.isOpen y‖ < η := by
    rw [← map_sub]
    exact (w.norm_act dom.isOpen _).trans_lt ((norm_sub_rev v y).trans_lt hv')
  have heq : η*(4+mass dom.bounded) = ε := div_mul_cancel₀ _
    (ne_of_gt (show 0 < 4 + mass dom.bounded by positivity))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w.operator dom.isOpen v) _).trans_lt
  linarith only [ht',hw',norm_sub_le_norm_sub_add_norm_sub x y v,hv',heq,hη]

end SingleControl.Reversal
