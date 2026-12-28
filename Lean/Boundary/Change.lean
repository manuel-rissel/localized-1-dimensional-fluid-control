module

public import Boundary.Regularity
public import Boundary.VectorEquiv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Poisson regularity in Cartesian and Euclidean coordinates

The two coordinate conventions carry the same Lebesgue measure. We compare
gradients directly using the variational equation and the closure of the
test gradients. This avoids any identification of the two Sobolev norms.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

variable {Ω : Set Plane}

abbrev region (Ω : Set Plane) := vectorEquiv '' Ω

theorem region_open (ho : IsOpen Ω) : IsOpen (region Ω) :=
  vectorEquiv.toHomeomorph.isOpenMap _ ho

theorem region_bounded (hb : Bornology.IsBounded Ω) : Bornology.IsBounded (region Ω) :=
  (hb.isCompact_closure.image vectorEquiv.continuous).isBounded.subset (image_mono subset_closure)

theorem product_volume : MeasurePreserving vectorEquiv.symm := by
  exact (measurePreserving_finTwoArrow (volume : Measure ℝ)).comp
    (PiLp.volume_preserving_ofLp (ι := Fin 2))

theorem plane_volume : MeasurePreserving vectorEquiv := by
  exact MeasurePreserving.symm vectorEquiv.symm.toHomeomorph.toMeasurableEquiv product_volume

theorem coord_volume (ho : IsOpen Ω) :
    MeasurePreserving vectorEquiv (volume.restrict Ω) (volume.restrict (region Ω)) := by
  have h := plane_volume.restrict_preimage (region_open ho).measurableSet
  rwa [region, Set.preimage_image_eq _ vectorEquiv.injective] at h

theorem inverse_volume (ho : IsOpen Ω) :
    MeasurePreserving vectorEquiv.symm (volume.restrict (region Ω)) (volume.restrict Ω) :=
  MeasurePreserving.symm vectorEquiv.toHomeomorph.toMeasurableEquiv (coord_volume ho)

theorem coord_integral (ho : IsOpen Ω) (f : Vec → ℝ) :
    (∫ x in Ω, f (vectorEquiv x)) = ∫ y in region Ω, f y :=
  (coord_volume ho).integral_comp vectorEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

theorem pull_support {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [Zero Z]
    {f : Y → Z} {g : X → Y} (hg : Continuous g) :
    tsupport (f ∘ g) ⊆ g ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage hg)

theorem test_support {Z : Type} [Zero Z] {q : Plane → Z} (hs : tsupport q ⊆ Ω) :
    tsupport (q ∘ vectorEquiv.symm) ⊆ region Ω :=
  fun x hx => ⟨vectorEquiv.symm x, hs (pull_support vectorEquiv.symm.continuous hx), vectorEquiv.apply_symm_apply x⟩

theorem support_test {q : Vec → ℝ} (hs : tsupport q ⊆ region Ω) :
    tsupport (q ∘ vectorEquiv) ⊆ Ω := by
  intro x hx
  obtain ⟨y,hy,h⟩ := hs (pull_support vectorEquiv.continuous hx)
  exact vectorEquiv.injective h ▸ hy

abbrev unit (i : Fin 2) : Vec := EuclideanSpace.single i 1

theorem e_axis (i : Fin 2) : vectorEquiv (axis i) = unit i := by
  fin_cases i <;> simp [axis,vectorEquiv_apply,vector,unit]

theorem deriv_pull {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {q : Plane → Z} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (x : Plane) (i : Fin 2) :
    fderiv ℝ (q ∘ vectorEquiv.symm) (vectorEquiv x) (unit i) = fderiv ℝ q x (axis i) := by
  rw [fderiv_comp _ ((hq.differentiable (by simp)) _) (vectorEquiv.symm.differentiable _),
    vectorEquiv.symm_apply_apply, vectorEquiv.symm.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ q x (vectorEquiv.symm (unit i)) = _
  rw [← e_axis, vectorEquiv.symm_apply_apply]

def euclidGrad (q : Vec → ℝ) (x : Vec) : Vec :=
  WithLp.toLp 2 (fun i : Fin 2 => fderiv ℝ q x (unit i))

theorem grad_pull {q : Plane → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (x : Plane) :
    euclidGrad (q ∘ vectorEquiv.symm) (vectorEquiv x) = gradient q x := by
  ext i
  change fderiv ℝ (q ∘ vectorEquiv.symm) (vectorEquiv x) (unit i) = _
  rw [deriv_pull hq]
  fin_cases i <;> simp [axis]

theorem pull_grad {q : Vec → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (x : Plane) :
    gradient (q ∘ vectorEquiv) x = euclidGrad q (vectorEquiv x) := by
  have h := grad_pull (hq.comp vectorEquiv.contDiff) x
  simpa [Function.comp_assoc] using h.symm

abbrev Field (Ω : Set Plane) := Lp Vec 2 (volume.restrict (region Ω))

def pull (ho : IsOpen Ω) : Field Ω →ₗᵢ[ℝ] H Ω :=
  Lp.compMeasurePreservingₗᵢ ℝ vectorEquiv (coord_volume ho)

theorem pull_ae (ho : IsOpen Ω) (v : Field Ω) :
    ⇑(pull ho v) =ᵐ[volume.restrict Ω] v ∘ vectorEquiv :=
  Lp.coeFn_compMeasurePreserving v (coord_volume ho)


def euclidLoad (ho : IsOpen Ω) (w : Scalar Ω) : Lp ℝ 2 (volume.restrict (region Ω)) :=
  -Lp.compMeasurePreserving vectorEquiv.symm (inverse_volume ho) w

theorem euclidLoad_ae (ho : IsOpen Ω) (w : Scalar Ω) :
    ∀ᵐ x ∂volume.restrict Ω, euclidLoad ho w (vectorEquiv x) = -w x := by
  have hn := Lp.coeFn_neg (Lp.compMeasurePreserving vectorEquiv.symm (inverse_volume ho) w)
  have hv := Lp.coeFn_compMeasurePreserving w (inverse_volume ho)
  filter_upwards [(coord_volume ho).quasiMeasurePreserving.ae_eq_comp hn,
    (coord_volume ho).quasiMeasurePreserving.ae_eq_comp hv] with x h1 h2
  simp only [Function.comp_apply, Pi.neg_apply, vectorEquiv.symm_apply_apply] at h1 h2
  exact h1.trans (congrArg Neg.neg h2)

theorem pull_inner (ho : IsOpen Ω) (v : Field Ω) (q : Vec → Vec) :
    (∫ x in Ω, ⟪q (vectorEquiv x), pull ho v x⟫_ℝ) = ∫ y in region Ω, ⟪q y,v y⟫_ℝ := by
  refine (integral_congr_ae ?_).trans (coord_integral ho fun y => ⟪q y,v y⟫_ℝ)
  filter_upwards [pull_ae ho v] with x hx
  rw [hx]; rfl

theorem pull_jet (ho : IsOpen Ω) (v : Field Ω) (D : Fin 2 → Field Ω)
    (hd : ∀ q : Vec → Vec, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ region Ω → ∀ i, (∫ x in region Ω, ⟪q x,D i x⟫_ℝ) =
        -(∫ x in region Ω, ⟪fderiv ℝ q x (unit i), v x⟫_ℝ)) :
    ∃ V : H1 Ω, V.val 0 = pull ho v := by
  let A : Jet Ω := WithLp.toLp 2 (Fin.cons (pull ho v) (fun i : Fin 2 => pull ho (D i)))
  refine ⟨⟨A,?_⟩,rfl⟩
  rw [mem_H1_iff]
  intro q hq k hs i
  have h := hd (q ∘ vectorEquiv.symm) (hq.comp vectorEquiv.symm.contDiff)
    (k.comp_homeomorph vectorEquiv.symm.toHomeomorph) (test_support hs) i
  rw [← pull_inner ho (D i), ← pull_inner ho v] at h
  simp only [Function.comp_apply, vectorEquiv.symm_apply_apply,deriv_pull hq] at h
  change (∫ x in Ω, ⟪q x, A i.succ x⟫_ℝ) = -(∫ x in Ω, ⟪fderiv ℝ q x (axis i),pull ho v x⟫_ℝ)
  simpa only [A, WithLp.ofLp_toLp,Fin.cons_succ] using h

theorem pull_equation {w ψ : Scalar Ω} {G : H Ω} (ho : IsOpen Ω) (hw : WeakPoisson w ψ G)
    (v : Field Ω) (he : ∀ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ region Ω → (∫ x in region Ω, ⟪euclidGrad q x,v x⟫_ℝ) =
        ∫ x in region Ω, q x * euclidLoad ho w x) (q : Plane → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (k : HasCompactSupport q) (hs : tsupport q ⊆ Ω) :
    ⟪gradTest Ω q hq k, G - pull ho v⟫_ℝ = 0 := by
  have h := he (q ∘ vectorEquiv.symm) (hq.comp vectorEquiv.symm.contDiff)
    (k.comp_homeomorph vectorEquiv.symm.toHomeomorph) (test_support hs)
  rw [← pull_inner ho v, ← coord_integral ho] at h
  simp only [grad_pull hq,Function.comp_apply,vectorEquiv.symm_apply_apply] at h
  rw [inner_sub_right,hw.test q hq k hs,sub_eq_zero,gradTest,inner_ofTest,h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [euclidLoad_ae ho w] with x hx
  rw [hx, mul_neg]

theorem pull_unique {w ψ : Scalar Ω} {G : H Ω} (ho : IsOpen Ω) (hw : WeakPoisson w ψ G)
    (v : Field Ω) (he : ∀ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q → HasCompactSupport q →
      tsupport q ⊆ region Ω → (∫ x in region Ω, ⟪euclidGrad q x,v x⟫_ℝ) =
        ∫ x in region Ω, q x * euclidLoad ho w x)
    (ha : ∃ t : ℕ → Field Ω, Tendsto t atTop (𝓝 v) ∧
      ∀ n, ∃ q : Vec → ℝ, ContDiff ℝ (⊤ : ℕ∞) q ∧ HasCompactSupport q ∧
        tsupport q ⊆ region Ω ∧ euclidGrad q =ᵐ[volume.restrict (region Ω)] ⇑(t n)) :
    G = pull ho v := by
  have test := pull_equation ho hw v he
  have zero (u : ℕ → H Ω) {a : H Ω} (h : Tendsto u atTop (𝓝 a))
      (h0 : ∀ n, ⟪u n,G - pull ho v⟫_ℝ = 0) : ⟪a,G - pull ho v⟫_ℝ = 0 :=
    tendsto_nhds_unique (h.inner (𝕜 := ℝ) (tendsto_const_nhds (x := G - pull ho v)))
      (tendsto_const_nhds.congr fun n => (h0 n).symm)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  obtain ⟨z,_,hz⟩ := hw.graph
  have h1 : ⟪G,G - pull ho v⟫_ℝ = 0 := by
    refine zero _ hz ?_
    intro n
    obtain ⟨hq,k,hs,_⟩ := representative_represents (z n)
    exact test _ hq k hs
  rw [inner_sub_left,h1,zero_sub,neg_eq_zero]
  obtain ⟨t,ht,hu⟩ := ha
  refine zero _ (((pull ho).continuous.tendsto v).comp ht) ?_
  intro n
  obtain ⟨q,hq,k,hs,hq'⟩ := hu n
  have eq : pull ho (t n) = gradTest Ω (q ∘ vectorEquiv) (hq.comp vectorEquiv.contDiff)
      (k.comp_homeomorph vectorEquiv.toHomeomorph) := by
    apply Lp.ext
    refine (pull_ae ho (t n)).trans ((coord_volume ho).quasiMeasurePreserving.ae_eq_comp
      hq'.symm |>.trans ?_)
    refine EventuallyEq.trans ?_ (gradTest_ae Ω _ _ _).symm
    exact Eventually.of_forall fun x => (pull_grad hq x).symm
  rw [Function.comp_apply,eq]
  exact test _ (hq.comp vectorEquiv.contDiff)
    (k.comp_homeomorph vectorEquiv.toHomeomorph) (support_test hs)

end LocalizedBoundary.Spatial
