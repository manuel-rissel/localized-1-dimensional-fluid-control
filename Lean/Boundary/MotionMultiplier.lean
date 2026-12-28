module

public import Boundary.CurlMultiplier
public import Boundary.BackgroundMultiplier
public import Boundary.SmoothBackground

/-!
# Multiplication by the controlled velocity

The smooth backgrounds contribute a continuous family of operators.
The remaining multiplier depends linearly on the Dirichlet gradient
and thus has square-integrable operator norm in time.
-/

@[expose] public noncomputable section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary
open Set Spatial MeasureTheory

variable {Ω Γ : Set Plane}

omit spatialPair in
private theorem product_add {u v f g : H Ω} {z : Scalar Ω}
    (hf : ∀ᵐ y ∂volume.restrict Ω, f y = z y • u y)
    (hg : ∀ᵐ y ∂volume.restrict Ω, g y = z y • v y) :
    ∀ᵐ y ∂volume.restrict Ω, (f + g) y = z y • (u + v) y := by
  filter_upwards [hf,hg,Lp.coeFn_add f g,Lp.coeFn_add u v] with y h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,smul_add]

omit spatialPair in
private theorem product_smul (r : ℝ) {u f : H Ω} {z : Scalar Ω}
    (hf : ∀ᵐ y ∂volume.restrict Ω, f y = z y • u y) :
    ∀ᵐ y ∂volume.restrict Ω, (r • f) y = z y • (r • u) y := by
  filter_upwards [hf,Lp.coeFn_smul r f,Lp.coeFn_smul r u] with y h₁ h₂ h₃
  rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_comm]

omit spatialPair in
private theorem family_mem {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {α β : ℝ → ℝ}
    (ha : Continuous α) (hb : Continuous β) (P Q : F) (R : E →L[ℝ] F)
    {G : ℝ → E} (hm : MemLp G 2 (volume.restrict (Icc a b))) :
    MemLp (fun t => α t • P + β t • Q + R (G t)) 2 (volume.restrict (Icc a b)) := by
  have hc : Continuous (fun t => α t • P + β t • Q) :=
    (ha.smul continuous_const).add (hb.smul continuous_const)
  have hu : MemLp (fun t => α t • P + β t • Q) 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  exact hu.add (R.comp_memLp' hm)

/-- Multiplication by the complete velocity along the controlled segment. -/
theorem TraceLifts.motion_multiplier {c : Chart Ω Γ} {w : HarmonicLifts c} (l : TraceLifts w)
    {a b : ℝ} {α β : ℝ → ℝ} (ha : Continuous α) (hb : Continuous β)
    {z : ℝ → Scalar Ω} {G : ℝ → H Ω} (hm : MemLp G 2 (volume.restrict (Icc a b)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc a b), DirichletGraph (z t) (G t)) :
    ∃ M : ℝ → Scalar Ω →L[ℝ] H Ω, MemLp M 2 (volume.restrict (Icc a b)) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : Scalar Ω, ∀ᵐ y ∂volume.restrict Ω,
        M t v y = v y • (l.motion α β z t).val 0 y := by
  obtain ⟨A,B,hA,hB⟩ := l.backgrounds
  obtain ⟨P,hP⟩ := A.multiplier w.mean.dom
  obtain ⟨Q,hQ⟩ := B.multiplier w.mean.dom
  obtain ⟨R,hR⟩ := w.mean.dom.curl_multiplier
  refine ⟨fun t => α t • P + β t • Q + R (G t), family_mem ha hb P Q R hm, ?_⟩
  filter_upwards [hg] with t ht
  intro v
  rw [l.motion_eq (A := A) (B := B) hA hB α β z t]
  change ∀ᵐ y ∂volume.restrict Ω, (α t • P v + β t • Q v + R (G t) v) y =
    v y • (α t • A.j.val 0 + β t • B.j.val 0 +
      val Ω (reconstruction w.mean.dom.curl_bijective (z t))) y
  exact product_add (product_add (product_smul (α t) (hP v)) (product_smul (β t) (hQ v)))
    (hR ht v)

end LocalizedBoundary
