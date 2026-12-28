module
public import SingleControl.SafeWord

/-! # Finite words from a prescribed family of fields

The same signed times have to work on the whole incident set. A step is
allowed only when every intermediate point stays in the open region.
-/
@[expose] public noncomputable section
namespace SingleControl.Bracket
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter Metric
open scoped Topology ContDiff

abbrev Fields := Set (Plane → Plane)

inductive Moves (A : Fields) (U : Set Plane) : Set Plane → (Plane → Plane) → Prop
  | stay {C} (h : C ⊆ U) : Moves A U C id
  | flow {C K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
      (hg : g.Z ∈ A) (t : ℝ) (safe : ∀ x ∈ C, ∀ b : ℝ, |b| ≤ |t| → g.Φ b x ∈ U) :
      Moves A U C (g.Φ t)
  | comp {C u v} (first : Moves A U C u) (last : Moves A U (u '' C) v) :
      Moves A U C (v ∘ u)

variable {A : Fields} {U C D : Set Plane} {u v : Plane → ℝ → Plane}

theorem Moves.mono {f : Plane → Plane} (h : Moves A U C f) (hd : D ⊆ C) :
    Moves A U D f := by
  induction h generalizing D with
  | stay hc => exact .stay (hd.trans hc)
  | flow g hg t hs => exact .flow g hg t fun x hx => hs x (hd hx)
  | comp _ _ hf hl => exact .comp (hf hd) (hl (image_mono hd))

def Small (A : Fields) (U : Set Plane) (u : Plane → ℝ → Plane) :=
  ∀ C : Set Plane, IsCompact C → C ⊆ U →
    ∀ᶠ s : ℝ in 𝓝 0, Moves A U C (fun x => u x s)

theorem uniform_zero (hu : IsOpen U) (hc : IsCompact C) (hi : C ⊆ U)
    (h : Continuous (fun p : ℝ × Plane => u p.2 p.1)) (hz : ∀ x, u x 0 = x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ C, ∀ t : ℝ, |t| ≤ r → u x t ∈ U := by
  have hs : ({0} : Set ℝ) ×ˢ C ⊆ (fun p : ℝ × Plane => u p.2 p.1) ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    simpa only [mem_preimage,ht,hz] using hi hx
  obtain ⟨V,W,hV,_,hv,hw,hj⟩ := generalized_tube_lemma isCompact_singleton hc
    (hu.preimage h) hs
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (hv (mem_singleton (0:ℝ))))
  refine ⟨r,hr,fun x hx t ht => @hj (t,x) ⟨hb ?_,hw hx⟩⟩
  simpa [mem_closedBall,Real.norm_eq_abs] using ht

theorem Small.thenDo (hu : IsOpen U) (hv : Small A U v) (ha : Small A U u)
    (h : Continuous (fun p : ℝ × Plane => u p.2 p.1)) (hz : ∀ x, u x 0 = x) :
    Small A U (fun x s => v (u x s) s) := by
  intro C hc hi
  obtain ⟨r,hr,hs⟩ := uniform_zero hu hc hi h hz
  let D := (fun p : ℝ × Plane => u p.2 p.1) '' (Icc (-r) r ×ˢ C)
  have hd : IsCompact D := (isCompact_Icc.prod hc).image h
  have hj : D ⊆ U := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact hs x hx t (abs_le.mpr ht)
  filter_upwards [ha C hc hi, hv D hd hj, Icc_mem_nhds (neg_lt_zero.mpr hr) hr]
    with s hs ht hk
  refine Moves.comp hs (ht.mono ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(s,x),⟨hk,hx⟩,rfl⟩

theorem small_flow {K : Set Plane} {ψ : Plane → ℝ} (g : Extension.Flow K ψ)
    (hg : g.Z ∈ A) (hu : IsOpen U) (a : ℝ) : Small A U (fun x s => g.Φ (a*s) x) := by
  intro C hc hi
  obtain ⟨r,hr,hs⟩ := uniform_zero (u := fun x s => g.Φ s x) hu hc hi g.joint.continuous g.identity
  have ht : Tendsto (fun s : ℝ => a*s) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul a
  filter_upwards [ht (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)] with s hb
  exact .flow g hg (a*s) fun x hx b h => hs x hx b (h.trans (abs_le.mpr hb))

end SingleControl.Bracket
