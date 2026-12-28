module

public import Boundary.Observations

/-! # Proposition 3.3. The order of the choices

The three metric spaces in the argument need not coincide. In particular,
the energy data at the switch and the target phase can have different means.
The map `j` embeds the space of terminal variations as an affine fibre.
-/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set Metric

variable {S X E : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H Y : Type} [MetricSpace H] [MetricSpace Y] {T : ℝ}

/-- Compact subsets of finite-dimensional spaces of regular data. -/
def TestSet (K : Set S) : Prop :=
  IsCompact K ∧ ∃ D : Submodule ℝ S, FiniteDimensional ℝ D ∧ K ⊆ D

theorem affine_testSet (s : S) (R : E →L[ℝ] S) (r : ℝ) :
    TestSet (Set.range fun p : closedBall (0 : E) r => s + R p) := by
  let D := Submodule.span ℝ ({s} : Set S) ⊔ LinearMap.range R.toLinearMap
  refine ⟨isCompact_range (continuous_const.add (R.continuous.comp continuous_subtype_val)),
    D,by unfold D; infer_instance,?_⟩
  rintro _ ⟨p,rfl⟩
  exact Submodule.mem_sup.mpr
    ⟨s,Submodule.subset_span (mem_singleton s),R p,⟨p.val,rfl⟩,rfl⟩

/-- Endpoint version of (3.5), measured in the energy metric. -/
def Uniform (T : ℝ) (comparison : ℝ → C(S,H)) (before : ℝ → Set H) : Prop :=
  ∀ b ∈ Ioo 0 T, ∀ K : Set S, TestSet K → ∀ γ : ℝ, 0 < γ →
    ∃ U : C(K,H), ∀ w, U w ∈ before b ∧ dist (U w) (comparison b w) < γ

/-- First fix the affine comparison family. Next fix the last interval
using the comparison family alone. Only then use continuity of the
nonlinear propagator on maps from this compact set to choose γ. -/
theorem match_of_uniform (i : S →L[ℝ] X) (hi : DenseRange i)
    (j : X → Y) (hj : Isometry j)
    (comparison : ℝ → C(S,H)) (before : ℝ → Set H) (attainable : Set X)
    (hshort : ∀ K : Set S, IsCompact K → ∀ η : ℝ, 0 < η →
      ∃ b ∈ Ioo 0 T, ∃ A : C(H,Y),
        (∀ w ∈ K, dist (A (comparison b w)) (j (i w)) < η) ∧
        (∀ z ∈ before b, ∃ x ∈ attainable, j x = A z))
    (hu : Uniform T comparison before)
    (P : X →L[ℝ] E) (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y-x‖ < ε ∧ P y = P x := by
  apply Boundary.approximate_and_match i hi P attainable _ x ε hε
  intro s R r _ η hη
  let Q := ↥(closedBall (0 : P.range) r)
  let w : C(Q,S) := ⟨fun p => s + R p,
    continuous_const.add (R.continuous.comp continuous_subtype_val)⟩
  let K := Set.range w
  have hK : TestSet K := affine_testSet s R r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let wk : C(Q,K) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  have hh := half_pos hη
  obtain ⟨b,hb,A,ha,hjoin⟩ := hshort K hK.1 _ hh
  let V : C(K,H) := ⟨fun z => comparison b z,(comparison b).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun U : C(K,H) => A.comp U) :=
    ContinuousMap.continuous_postcomp A
  obtain ⟨γ,hγ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := V)) _ hh
  obtain ⟨U,hU⟩ := hu b hb K hK γ hγ
  have hclose : dist (A.comp U) (A.comp V) < η/2 :=
    hd ((ContinuousMap.dist_lt_iff hγ).mpr (fun z => (hU z).2))
  choose y hy he using fun z => hjoin (U z) (hU z).1
  have hc' : Continuous y := hj.isEmbedding.continuous_iff.mpr
    ((A.comp U).continuous.congr fun z => (he z).symm)
  refine ⟨⟨y ∘ wk,hc'.comp wk.continuous⟩,fun p => hy (wk p),fun p => ?_⟩
  change ‖y (wk p) - i (w p)‖ < η
  rw [← dist_eq_norm,← hj.dist_eq,he]
  exact (dist_triangle _ (A (V (wk p))) _).trans_lt
    ((add_lt_add ((ContinuousMap.dist_lt_iff hh).mp hclose (wk p))
      (ha (w p) (wk p).property)).trans_eq (add_halves η))

/-- A switch sufficiently close to the final time, with strictly
positive duration on each side. -/
theorem switch {δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∃ b ∈ Ioo 0 T, T-b < δ := by
  obtain ⟨b,hb,h⟩ := exists_between (max_lt hT (sub_lt_self T hδ))
  exact ⟨b,⟨(le_max_left _ _).trans_lt hb,h⟩,
    by linarith [show T-δ < b from (le_max_right _ _).trans_lt hb]⟩

end Planar.Approximation
