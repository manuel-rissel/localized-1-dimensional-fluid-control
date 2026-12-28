module

public import Planar.Approximation.Matching

/-! # Proposition 3.3 with endpoint selectors for arbitrarily late switches

Only affine images of closed balls in the observation range enter the
Brouwer argument. The switch may depend on this image. The requested
accuracy is chosen *after* the switch, to accommodate continuity of the
last uncontrolled evolution.
-/

@[expose] public noncomputable section
namespace Planar.Approximation
open Set Metric

variable {S X E : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H Y : Type} [MetricSpace H] [MetricSpace Y] {T : ℝ}

/-- A local hypothesis for a fixed finite-dimensional observation range. -/
def LateSelectors (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (comparison : ℝ → C(S,H)) (before : ℝ → Set H) : Prop :=
  ∀ (s : S) (R : F →L[ℝ] S) (r : ℝ), 0 < r →
    let K := Set.range fun p : closedBall (0 : F) r => s + R p
    ∀ δ : ℝ, 0 < δ → ∃ b ∈ Ioo 0 T, T-b < δ ∧
      ∀ γ : ℝ, 0 < γ → ∃ U : C(K,H),
        ∀ w, U w ∈ before b ∧ dist (U w) (comparison b w) < γ

/-- The uniform endpoint version of (3.5) supplies the local hypothesis. -/
theorem Uniform.late {comparison : ℝ → C(S,H)} {before : ℝ → Set H}
    (hu : Uniform T comparison before) (hT : 0 < T) :
    LateSelectors E T comparison before := by
  intro s R r _ K δ hδ
  obtain ⟨b,hb,hd⟩ := switch hT hδ
  exact ⟨b,hb,hd,hu b hb K (affine_testSet s R r)⟩

/-- Specialize directly to the range of an arbitrary finite observation. -/
theorem Uniform.late_range {comparison : ℝ → C(S,H)} {before : ℝ → Set H}
    (hu : Uniform T comparison before) (hT : 0 < T) (P : X →L[ℝ] E) :
    LateSelectors P.range T comparison before :=
  hu.late hT

/-- Use a late switch good for the comparison family. At that switch
choose the endpoint accuracy by continuity on the compact test set. -/
theorem match_of_late (i : S →L[ℝ] X) (hi : DenseRange i)
    (j : X → Y) (hj : Isometry j)
    (comparison : ℝ → C(S,H)) (before : ℝ → Set H) (attainable : Set X)
    (hshort : ∀ K : Set S, IsCompact K → ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ Ioo 0 T, T-b < δ → ∃ A : C(H,Y),
        (∀ w ∈ K, dist (A (comparison b w)) (j (i w)) < η) ∧
        (∀ z ∈ before b, ∃ x ∈ attainable, j x = A z))
    (P : X →L[ℝ] E) (hu : LateSelectors P.range T comparison before)
    (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ attainable, ‖y-x‖ < ε ∧ P y = P x := by
  apply Boundary.approximate_and_match i hi P attainable _ x ε hε
  intro s R r hr η hη
  let Q := ↥(closedBall (0 : P.range) r)
  let w : C(Q,S) := ⟨fun p => s + R p,
    continuous_const.add (R.continuous.comp continuous_subtype_val)⟩
  let K := Set.range w
  have hK : TestSet K := affine_testSet s R r
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let wk : C(Q,K) := ⟨fun p => ⟨w p,p,rfl⟩,w.continuous.subtype_mk _⟩
  have hh := half_pos hη
  obtain ⟨δ,hδ,hcloseT⟩ := hshort K hK.1 _ hh
  obtain ⟨b,hb,hd,hsel⟩ := hu s R r hr δ hδ
  obtain ⟨A,ha,hjoin⟩ := hcloseT b hb hd
  let V : C(K,H) := ⟨fun z => comparison b z,(comparison b).continuous.comp continuous_subtype_val⟩
  have hc : Continuous (fun U : C(K,H) => A.comp U) :=
    ContinuousMap.continuous_postcomp A
  obtain ⟨γ,hγ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := V)) _ hh
  obtain ⟨U,hU⟩ := hsel γ hγ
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

end Planar.Approximation
