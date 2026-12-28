module
public import SingleControl.ClearanceBridgeVaryStrong

/-! # Backward transport through any compact graph of final sets -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.Reset
variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}

open SingleControl.Chart Metric

variable {E H₀ : Set Plane} {η r L ε : ℝ}
  {Q : Set (Scalar Ω)} {A : Type} {p w : A → Cut.Passage Ω} {back : Plane → Plane}

variable {S : A → ℝ} {C : A → Set Plane} {lo hi : ℝ}

variable {G' J' : ℝ → RunLeg Ω}

variable [TopologicalSpace A]

/-- Final sets need only have compact graph. Their sizes and shapes may
vary with the parameter. -/
theorem compact_union (D : Set (A × Plane)) (hD : IsCompact D)
    (hs : Continuous S) (hb : ∀ i, S i ≤ hi)
    (hZ : Continuous (fun q : ℝ × Plane => Z.Φ q.1 q.2)) :
    IsCompact (⋃ i, Icc (0:ℝ) (S i) ×ˢ (Z.Φ (-S i) '' {x | (i,x) ∈ D})) := by
  let H := (Icc (0:ℝ) hi ×ˢ D) ∩ {q : ℝ × A × Plane | q.1 ≤ S q.2.1}
  have hc : IsCompact H := (isCompact_Icc.prod hD).inter_right
    (isClosed_le continuous_fst (hs.comp continuous_snd.fst))
  let F := fun q : ℝ × A × Plane => (q.1,Z.Φ (-S q.2.1) q.2.2)
  have hf : Continuous F :=
    continuous_fst.prodMk (hZ.comp ((hs.comp continuous_snd.fst).neg.prodMk continuous_snd.snd))
  have he : F '' H = ⋃ i, Icc (0:ℝ) (S i) ×ˢ (Z.Φ (-S i) '' {x | (i,x) ∈ D}) := by
      ext ⟨t,x⟩
      constructor
      · rintro ⟨⟨r,i,y⟩,⟨⟨hr,hy⟩,ht⟩,h⟩
        rw [← h]
        exact mem_iUnion.mpr ⟨i,⟨hr.1,ht⟩,y,hy,rfl⟩
      intro h
      obtain ⟨i,ht,y,hy,hx⟩ := mem_iUnion.mp h
      exact ⟨(t,i,y),⟨⟨⟨ht.1,ht.2.trans (hb i)⟩,hy⟩,ht.2⟩,Prod.ext rfl hx⟩
  rw [← he]
  exact hc.image hf

theorem UniformPair.backward (h : UniformPair Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hwall : E ⊆ frontier Ω) (hne : E.Nonempty) (D : Set (A × Plane)) (hD : IsCompact D) (hs : Continuous S)
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x, (i,x) ∈ D → Z.Φ (-t) x ∉ E)
    (hlo : 0 < lo) (hh : lo ≤ hi) (hS : ∀ i, S i ∈ Icc lo hi) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hQ : IsCompact Q) (hε : 0 < ε) (hι : 0 < ι)
    (hw : ∀ i, (w i).active = (p i).active) (hback : ∀ i, EqOn (w i).back (Z.Φ (-S i) ∘ (p i).back) (p i).active)
    (hstay : ∀ i, ∀ x ∈ (p i).active, (i,(p i).back x) ∈ D) (N : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ width hi n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∀ i, ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
          (∃ z, Played (G' (width (S i) n)) (J' (width (S i) n)) (⇑F) a x ds z) ∧
          ∀ z, Played (G' (width (S i) n)) (J' (width (S i) n)) (⇑F) a x ds z →
            ∀ y ∈ Q, ‖(p i).operator dom.isOpen z - (w i).operator dom.isOpen y‖ < ‖x-y‖ + ε := by
  refine h.strong dom hz he hwall hne (compact_union (Z := Z) D hD hs
    (fun i => (hS i).2) Z.joint.continuous) ?_ hlo hh hS hP ha hab hb hQ hε hι hw hback
    (fun i x hx => ⟨_,hstay i x hx,rfl⟩) N
  rintro i t ht _ ⟨x,hx,rfl⟩
  rw [← Z.group,show t + -S i = -(S i-t) by ring]
  exact hp i _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩ x hx

end SingleControl.ClearanceBridge.Vary
