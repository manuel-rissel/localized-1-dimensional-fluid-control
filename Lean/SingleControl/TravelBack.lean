module
public import SingleControl.TravelStrong
public import SingleControl.InletClearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversal from the observation set, in the order of the backward map -/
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

variable {C E : Set Plane} {η r L S ε : ℝ}
  {Q : Set (Scalar Ω)} {p w : Cut.Passage Ω}
  {G' J' : ℝ → RunLeg Ω}

theorem PairReady.backward (h : PairReady Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (hc : IsCompact C)
    (hp : ∀ t ∈ Icc (0:ℝ) S, ∀ x ∈ C, Z.Φ (-t) x ∉ E)
    (hS : 0 < S) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hQ : IsCompact Q) (hε : 0 < ε) (hι : 0 < ι)
    (hw : w.active = p.active) (hback : EqOn w.back (Z.Φ (-S) ∘ p.back) p.active)
    (hstay : MapsTo p.back p.active C) (N : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < width S n ∧ width S n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
          (∃ z, Played (G' (width S n)) (J' (width S n)) (⇑F) a x ds z) ∧
          ∀ z, Played (G' (width S n)) (J' (width S n)) (⇑F) a x ds z →
            ∀ y ∈ Q, ‖p.operator dom.isOpen z - w.operator dom.isOpen y‖ < ‖x-y‖ + ε := by
  have hc' : IsCompact (Z.Φ (-S) '' C) :=
    hc.image (Z.joint.continuous.comp (continuous_const.prodMk continuous_id))
  apply h.strong dom hz he hwall hne hc' _ hS hP ha hab hb hQ hε hι hw hback
    (fun x hx => mem_image_of_mem _ (hstay hx)) N
  rintro t ht _ ⟨x,hx,rfl⟩
  rw [← Z.group,show t + -S = -(S-t) by ring]
  exact hp _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ x hx

end SingleControl.Reversal
