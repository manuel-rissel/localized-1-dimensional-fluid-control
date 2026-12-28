module
public import SingleControl.MotionUniqueLady

/-!
# The physical vorticity flux

The L² product exists for the actual spatial fields. As in Boundary.ScalarProduct,
a closed graph gives a measurable choice of representatives in time. The
argument here allows nonzero normal velocity and nonzero vorticity trace.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}


def Product (w : Scalar Ω) (u p : H Ω) : Prop :=
  ⇑p =ᵐ[volume.restrict Ω] fun x => w x • u x

open scoped ENNReal in
theorem four_pair : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.ofReal_toReal (show (4:ℝ≥0∞)⁻¹ + 4⁻¹ ≠ ⊤ by finiteness),
    ← ENNReal.ofReal_toReal (show (2:ℝ≥0∞)⁻¹ ≠ ⊤ by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num


theorem product_exists {w : Scalar Ω} {u : H Ω}
    (hw : MemLp (⇑w) 4 (volume.restrict Ω)) (hu : MemLp (⇑u) 4 (volume.restrict Ω)) :
    ∃ p, Product w u p := by
  let := four_pair
  have h : MemLp (⇑w • ⇑u) 2 (volume.restrict Ω) := hw.smul hu
  exact ⟨h.toLp _,h.coeFn_toLp⟩

theorem Product.bound {w : Scalar Ω} {u p : H Ω}
    (hp : Product w u p) {C D : ℝ}
    (hw : Fourth Ω (⇑w) C) (hu : Fourth Ω (⇑u) D) :
    ‖p‖ ^ 2 ≤ C * D := by
  let := four_pair
  have he : ‖p‖ ≤ (eLpNorm (⇑w) 4 (volume.restrict Ω)).toReal *
      (eLpNorm (⇑u) 4 (volume.restrict Ω)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hp,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hw.mem.eLpNorm_ne_top hu.mem.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hw.mem.aestronglyMeasurable hu.mem.aestronglyMeasurable)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul hw.bound hu.bound (sq_nonneg _) ((sq_nonneg _).trans hw.bound)

private def productGraph (Ω : Set Plane) : Set ((Scalar Ω × H Ω) × H Ω) :=
  {p | ⇑p.2 =ᵐ[volume.restrict Ω] fun x => p.1.1 x • p.1.2 x}

private theorem productGraph_closed : IsClosed (productGraph Ω) := by
  apply IsSeqClosed.isClosed
  intro a p ha hp
  obtain ⟨i,hi,hi'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hp.fst_nhds.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨j,hj,hj'⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hp.fst_nhds.snd_nhds.comp hi.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hp.snd_nhds.comp (hi.tendsto_atTop.comp hj.tendsto_atTop))).exists_seq_tendsto_ae
  have h : ∀ᵐ x ∂volume.restrict Ω, ∀ n, (a n).2 x = (a n).1.1 x • (a n).1.2 x :=
    ae_all_iff.mpr ha
  unfold productGraph
  filter_upwards [hi',hj',hk',h] with x h₁ h₂ h₃ he
  have h₄ := (h₁.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)).smul
    (h₂.comp hk.tendsto_atTop)
  exact tendsto_nhds_unique h₃ (h₄.congr' (Eventually.of_forall fun n => (he (i (j (k n)))).symm))


private theorem measurable_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [PolishSpace X] [PolishSpace Y] [Nonempty Y]
    {s : Set (X × Y)} (hs : IsClosed s) (hi : InjOn Prod.fst s) :
    ∃ P : X → Y, Measurable P ∧ ∀ x y, (x,y) ∈ s → P x = y := by
  have he := ContinuousOn.measurableEmbedding hs.measurableSet continuous_fst.continuousOn hi
  obtain ⟨P,hP,hPe⟩ := he.exists_measurable_extend
    (measurable_snd.comp measurable_subtype_coe) (fun _ => inferInstance)
  exact ⟨P,hP,fun x y hxy => congrFun hPe ⟨(x,y),hxy⟩⟩

theorem measurable_product {μ : Measure ℝ} {u : ℝ → H Ω} {z : ℝ → Scalar Ω}
    (hu : AEStronglyMeasurable u μ) (hz : AEStronglyMeasurable z μ)
    (hg : ∀ᵐ t ∂μ, ∃ p, Product (z t) (u t) p) :
    ∃ P : ℝ → H Ω, AEStronglyMeasurable P μ ∧ ∀ᵐ t ∂μ, Product (z t) (u t) (P t) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Scalar Ω) := borel _
  let : BorelSpace (Scalar Ω) := ⟨rfl⟩
  let : MeasurableSpace (H Ω) := borel _
  let : BorelSpace (H Ω) := ⟨rfl⟩
  have hinj : InjOn Prod.fst (productGraph Ω) := by
    rintro ⟨p,f⟩ hf ⟨q,g⟩ hq hpq
    change p = q at hpq
    subst q
    exact Prod.ext rfl (Lp.ext (EventuallyEq.trans hf (EventuallyEq.symm hq)))
  let : SecondCountableTopology (H Ω) := inferInstance
  let : SecondCountableTopology (Scalar Ω) := inferInstance
  let : PolishSpace (H Ω) := inferInstance
  let : PolishSpace (Scalar Ω) := inferInstance
  let : BorelSpace (Scalar Ω × H Ω) := inferInstance
  obtain ⟨P,hP,hPe⟩ := measurable_graph productGraph_closed hinj
  refine ⟨fun t => P (z t,u t),(hP.comp_aemeasurable (hz.prodMk hu).aemeasurable).aestronglyMeasurable,?_⟩
  filter_upwards [hg] with t ht
  obtain ⟨p,hp⟩ := ht
  rw [hPe (z t,u t) p hp]
  exact hp

end SingleControl.Wall.Kinetic
