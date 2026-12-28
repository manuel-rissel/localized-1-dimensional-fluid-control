module

public import SingleControl.PulseInputs
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compact extraction for nonmetrizable parameter spaces

Only the images of the data and rate maps need be sequentially compact.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough

variable {E : Type} [TopologicalSpace E] {P : Type} [TopologicalSpace P]
  {Ω : Set Plane} {m : ℕ} {T x y : ℝ}

def Tracks (p : (ℕ → E) → E → Prop) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : FirstCountableTopology S)
    (f : E → S), Continuous f ∧ ∀ u v, Tendsto (f ∘ u) atTop (𝓝 (f v)) → p u v

namespace Tracks

variable {p q : (ℕ → E) → E → Prop}

theorem mono (h : Tracks p) (h' : ∀ u v, p u v → q u v) : Tracks q := by
  obtain ⟨S,t,a,f,hf,hf'⟩ := h
  exact ⟨S,t,a,f,hf,fun u v ht => h' u v (hf' u v ht)⟩

theorem and (h : Tracks p) (h' : Tracks q) : Tracks (fun u v => p u v ∧ q u v) := by
  obtain ⟨S,t,a,f,hf,hf'⟩ := h
  obtain ⟨R,s,b,g,hg,hg'⟩ := h'
  exact ⟨S × R,inferInstance,inferInstance,fun w => (f w,g w),hf.prodMk hg,
    fun u v ht => ⟨hf' u v ((continuous_fst.tendsto _).comp ht),
      hg' u v ((continuous_snd.tendsto _).comp ht)⟩⟩

theorem image {S : Type} [TopologicalSpace S] [FirstCountableTopology S] {f : E → S}
    (hf : Continuous f) :
    Tracks (fun u v => Tendsto (fun n => f (u n)) atTop (𝓝 (f v))) :=
  ⟨S,inferInstance,inferInstance,f,hf,fun _ _ ht => ht⟩

theorem subseq [CompactSpace E] (h : Tracks p) (u : ℕ → E) :
    ∃ (v : E) (σ : ℕ → ℕ), StrictMono σ ∧ p (u ∘ σ) v := by
  obtain ⟨S,t,a,f,hf,hf'⟩ := h
  obtain ⟨_,⟨v,_,rfl⟩,σ,hσ,ht⟩ := (isCompact_univ.image hf).tendsto_subseq
    (x := f ∘ u) (fun n => ⟨u n,mem_univ _,rfl⟩)
  exact ⟨v,σ,hσ,hf' _ _ ht⟩

theorem rates (B : Program P m) {k : E → P} (hk : Continuous k)
    (hg : ∀ j, Continuous (fun a : P × ℝ => B.g a.1 j a.2)) :
    Tracks (fun u v => ∀ j, TendstoUniformlyOn
      (fun n => B.g (k (u n)) j) (B.g (k v) j) atTop (Icc x y)) := by
  let g (s : E) (j : Fin m) : C(Icc x y,ℝ) :=
    ⟨fun t => B.g (k s) j t,(hg j).comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hc : Continuous g := by
    apply continuous_pi
    intro j
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((hg j).comp ((hk.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  apply (image hc).mono
  intro u v h j
  have ht := tendsto_pi_nhds.mp h j
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro t hmem
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := g (u n) j) (g := g v j) ⟨t,hmem⟩).trans_lt hn

end Tracks
end SingleControl.Pulse.Cartesian
