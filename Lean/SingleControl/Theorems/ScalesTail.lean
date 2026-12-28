module
public import SingleControl.InteriorBridgeCriterion

/-! # Quotient rank on a tail of the shrinking annuli

Transfer finite rank between chart representatives and actual Sobolev classes.
Only the paired fields on the specified set of indices need to agree.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Scales
open Set Filter Metric
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open SingleControl.InteriorBridge.Scales (Annuli Tail Streams)
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm

variable {V W X Y I : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Every fixed cutoff gives the same finiteness test. -/
theorem tail_iff_from (z : ℕ → V) (N : ℕ) :
    Tail z ↔ FiniteDimensional ℝ (Submodule.span ℝ (z '' Ici N)) := by
  refine ⟨?_,fun h => ⟨N,h⟩⟩
  rintro ⟨M,hM⟩
  let : FiniteDimensional ℝ (Submodule.span ℝ (z '' Iio M)) :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iio M).image z)
  have hh : Submodule.span ℝ (z '' Ici N) ≤
      Submodule.span ℝ (z '' Iio M) ⊔ Submodule.span ℝ (z '' Ici M) := by
    rw [← Submodule.span_union]
    apply Submodule.span_mono
    rintro _ ⟨i,_,rfl⟩
    rcases lt_or_ge i M with hi | hi
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨i,hi,rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hh) (Submodule.inclusion_injective hh)

/-- A cutoff can satisfy any eventual geometric condition, separately for each centre. -/
theorem tail_iff_safe (z : ℕ → V) {safe : ℕ → Prop} (hs : ∀ᶠ i in atTop, safe i) :
    Tail z ↔ ∃ N : ℕ, (∀ i ≥ N, safe i) ∧
      FiniteDimensional ℝ (Submodule.span ℝ (z '' Ici N)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  exact ⟨fun h => ⟨N,hN,(tail_iff_from z N).mp h⟩,fun ⟨M,_,hm⟩ => ⟨M,hm⟩⟩

/-- Both lists of classes are images of the paired fields. Their kernels agree
on this span, so the quotient by that common kernel gives the same rank test. -/
theorem rank_iff (R : Submodule ℝ (X × Y)) (f : X →ₗ[ℝ] V) (g : Y →ₗ[ℝ] W)
    (hk : ∀ x y, (x,y) ∈ R → (f x = 0 ↔ g y = 0))
    (u : I → X) (v : I → Y) (s : Set I) (h : ∀ i ∈ s, (u i,v i) ∈ R) :
    FiniteDimensional ℝ (Submodule.span ℝ ((f ∘ u) '' s)) ↔
      FiniteDimensional ℝ (Submodule.span ℝ ((g ∘ v) '' s)) := by
  let S := Submodule.span ℝ ((fun i => (u i,v i)) '' s)
  have hs : S ≤ R := Submodule.span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact h i hi)
  let F := (f.comp (LinearMap.fst ℝ X Y)).comp S.subtype
  let G := (g.comp (LinearMap.snd ℝ X Y)).comp S.subtype
  have hf : F.range = Submodule.span ℝ ((f ∘ u) '' s) := by
    unfold F
    rw [LinearMap.range_comp,Submodule.range_subtype]
    unfold S
    rw [Submodule.map_span,image_image]
    rfl
  have hg : G.range = Submodule.span ℝ ((g ∘ v) '' s) := by
    unfold G
    rw [LinearMap.range_comp,Submodule.range_subtype]
    unfold S
    rw [Submodule.map_span,image_image]
    rfl
  have he : F.ker = G.ker := by
    ext z
    exact hk z.val.1 z.val.2 (hs z.property)
  rw [← hf,← hg]
  have e := F.quotKerEquivRange
  rw [he] at e
  let L := e.symm.trans G.quotKerEquivRange
  exact ⟨fun _ => L.finiteDimensional,fun _ => L.symm.finiteDimensional⟩

theorem tail_iff (R : Submodule ℝ (X × Y)) (f : X →ₗ[ℝ] V) (g : Y →ₗ[ℝ] W)
    (hk : ∀ x y, (x,y) ∈ R → (f x = 0 ↔ g y = 0))
    (u : ℕ → X) (v : ℕ → Y) (h : ∀ᶠ i in atTop, (u i,v i) ∈ R) :
    Tail (f ∘ u) ↔ Tail (g ∘ v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  rw [tail_iff_from _ N,tail_iff_from (g ∘ v) N]
  exact rank_iff R f g hk u v _ hN

theorem fits (a : Annuli) {O : Set Plane} {y : Plane} (hO : IsOpen O) (hy : y ∈ O) :
    ∀ᶠ i in atTop, closure (disk y (a.R i)) ⊆ O := by
  have hop := hO.preimage Complex.equivRealProdCLM.continuous
  have hmem : euc y ∈ Complex.equivRealProdCLM ⁻¹' O := by simpa using hy
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hop _ hmem
  filter_upwards [a.small.eventually (gt_mem_nhds hd)] with i hi
  refine (closure_disk_small (a.outer i) hi).trans ?_
  intro x hx
  have hh : euc x ∈ ball (euc y) d := (mem_disk hd).mp hx
  simpa using hb hh

theorem stream_fits (a : Annuli) (y : Plane) (i : ℕ) :
    tsupport (move (a.ψ i) y) ⊆ disk y (a.R i) := by
  intro x hx
  have ht : x-y ∈ tsupport (a.ψ i) :=
    tsupport_comp_subset_preimage (a.ψ i) (continuous_id.sub continuous_const) hx
  rw [mem_disk (a.outer i)]
  simpa [dist_eq_norm,map_sub] using (a.shell i _ ht).2

/-- Compact smooth stream functions on a given disk. -/
def Tests (D : Set Plane) : Set (Plane → ℝ) :=
  {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ D}

theorem test_image (D : Set Plane) (f : (Plane → Plane) →ₗ[ℝ] V) :
    (f ∘ (fun g : Tests D => Extension.field g.val)) '' univ = f '' Streams D := by
  ext z
  constructor
  · rintro ⟨⟨g,hg,hc,hs⟩,_,rfl⟩
    exact ⟨_,⟨g,hg,hc,hs,rfl⟩,rfl⟩
  · rintro ⟨_,⟨g,hg,hc,hs,rfl⟩,rfl⟩
    exact ⟨⟨g,hg,hc,hs⟩,mem_univ _,rfl⟩

end SingleControl.Theorems.Scales
