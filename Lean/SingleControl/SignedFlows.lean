module
public import SingleControl.Invariant
public import SingleControl.Interchange

/-! # Signed motions and a single family of harmonic sources -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Bracket
open Set Filter
open scoped Topology ContDiff

variable {Ω Γ U E C : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow (closure Ω) ψ)
    {t ε : ℝ}

def reverse : Extension.Flow (closure Ω) (-ψ) where
  Z := -g.Z
  Φ := fun s => g.Φ (-s)
  agree := by
    intro x hx
    rw [Pi.neg_apply,g.agree x hx]
    simp [Extension.field,fderiv_neg]
  smooth := g.smooth.neg
  identity := by simp [g.identity]
  group := by intro a b x; rw [neg_add,g.group]
  curve := by
    intro x s
    simpa using! (g.curve x (-s)).scomp s (hasDerivAt_id' s).neg
  joint := g.joint.comp (contDiff_fst.neg.prodMk contDiff_snd)
  area := fun s x => g.area (-s) x
  bounded := by
    obtain ⟨A,hA⟩ := g.bounded
    exact ⟨A,fun x => by simpa using hA x⟩

theorem supported (dom : Domain Ω Γ) (hU : Ω ⊆ U)
    (hp : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ω) (t : ℝ) :
    MapsTo (g.Φ t) (closure Ω ∩ U) U := by
  intro x hx
  by_cases h : x ∈ Ω
  · exact hU (Planar.Interior.Transport.preserves dom g hp (Hamilton.wall dom hs) t h)
  · have hz : g.Z x = 0 := by
      rw [g.agree x hx.1]
      simp [Extension.field,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport ψ from fun h' => h (hs h'))]
    rw [Hamilton.stationary g hz t]
    exact hx.2

theorem positive_time (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hu : IsOpen U) (hi : Ω ⊆ U) (hd : Disjoint U (frontier Ω ∩ E))
    (hp : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ω)
    (hc : IsCompact C) (hC : C ⊆ closure Ω ∩ U) (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ f, Moves (sources Ω E) U C f ∧ ∀ x ∈ C, dist (f x) (g.Φ t x) < ε := by
  have hv := generate dom ho ha hu hd (hp.of_le (by simp)) hs
  have hag : EqOn (Extension.field ψ) g.Z (U ∩ closure Ω) :=
    fun x hx => (g.agree x hx.2).symm
  exact realize_in g hu isClosed_closure
    (fun _ h => preserve dom hu hd h (hC.trans inter_subset_left))
    (hv.congr hag) hc ht (fun x hx s _ => supported g dom hi hp hs s (hC hx)) he

theorem signed_time (dom : Domain Ω Γ) (ho : IsOpen E) (ha : (frontier Ω ∩ E).Nonempty)
    (hu : IsOpen U) (hi : Ω ⊆ U) (hd : Disjoint U (frontier Ω ∩ E))
    (hp : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ω)
    (hc : IsCompact C) (hC : C ⊆ closure Ω ∩ U) (t : ℝ) (he : 0 < ε) :
    ∃ f, Moves (sources Ω E) U C f ∧ ∀ x ∈ C, dist (f x) (g.Φ t x) < ε := by
  rcases le_total 0 t with ht | ht
  · exact positive_time g dom ho ha hu hi hd hp hs hc hC ht he
  · have hh : tsupport (-ψ) ⊆ Ω := by simpa using hs
    obtain ⟨f,hf,he'⟩ := positive_time (reverse g) dom ho ha hu hi hd hp.neg hh
      hc hC (neg_nonneg.mpr ht) he
    exact ⟨f,hf,by simpa [reverse] using he'⟩

end SingleControl.Chart
