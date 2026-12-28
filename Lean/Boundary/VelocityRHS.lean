module
public import Boundary.ForcedEvolution

/-!
# The momentum equation with values in the dual of the velocity space

The stress rows belong to L² in time by interpolation and the essential
velocity bound. Pairing these rows with the two spatial derivatives gives
one square-integrable functional for all tests. Its evaluation on a
velocity mode recovers the integrated equation with the original force.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {K ν T : ℝ}

def testPair {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : U →L[ℝ] V) : V →L[ℝ] U →L[ℝ] ℝ :=
  ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).comp A).flip

def testDerivative (Ω : Set Plane) (j : Fin 2) : X Ω →L[ℝ] H Ω :=
  (coord Ω j.succ).comp (X Ω).subtypeL

def velocityRHS (l : VelocityInterpolation Ω K) (ν : ℝ)
    (F : ℝ → H Ω) (w : ℝ → X Ω) (t : ℝ) : X Ω →L[ℝ] ℝ :=
  testPair (val Ω) (F t) - ν • testPair (curl Ω) (curl Ω (w t)) +
    ∑ j : Fin 2, testPair (testDerivative Ω j) (l.row j (w t) (w t))

theorem velocityRHS_apply (l : VelocityInterpolation Ω K) (ν : ℝ)
    (F : ℝ → H Ω) (w : ℝ → X Ω) (t : ℝ) (v : X Ω) :
    velocityRHS l ν F w t v = ⟪val Ω v,F t⟫_ℝ -
      ν * ⟪curl Ω v,curl Ω (w t)⟫_ℝ - convectionForm l (w t) (w t) v := by
  rw [velocityRHS,add_apply,sum_apply,
    convectionForm,sub_neg_eq_add]
  rfl

/-- The interpolation constant is used only for integrability. -/
theorem velocityRHS_indep {K K' : ℝ} (l : VelocityInterpolation Ω K)
    (l' : VelocityInterpolation Ω K') (ν : ℝ) (F : ℝ → H Ω) (w : ℝ → X Ω) :
    velocityRHS l ν F w = velocityRHS l' ν F w := by
  have he (j : Fin 2) (v : X Ω) : l.row j v v = l'.row j v v :=
    Lp.ext ((l.row_ae j v v).trans (l'.row_ae j v v).symm)
  funext t
  simp only [velocityRHS,he]

private theorem rhs_sum_memLp {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure ℝ}
    (A : V →L[ℝ] Y) (B : W →L[ℝ] Y) (D : Fin 2 → V →L[ℝ] Y) (ν : ℝ)
    {f : ℝ → V} {g : ℝ → W} {b : Fin 2 → ℝ → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hb : ∀ j, MemLp (b j) 2 μ) :
    MemLp (fun t => A (f t) - ν • B (g t) + ∑ j : Fin 2, D j (b j t)) 2 μ := by
  have hs := memLp_finsetSum Finset.univ (f := fun j => D j ∘ b j)
    (fun j _ => (D j).comp_memLp' (hb j))
  exact ((A.comp_memLp' hf).sub ((B.comp_memLp' hg).const_smul ν)).add hs

private theorem paired_memLp {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {μ : Measure ℝ}
    (A : U →L[ℝ] V) (B : U →L[ℝ] W) (D : Fin 2 → U →L[ℝ] V) (ν : ℝ)
    {f : ℝ → V} {g : ℝ → W} {b : Fin 2 → ℝ → V}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hb : ∀ j, MemLp (b j) 2 μ) :
    MemLp (fun t => testPair A (f t) - ν • testPair B (g t) +
      ∑ j : Fin 2, testPair (D j) (b j t)) 2 μ :=
  rhs_sum_memLp (Y := U →L[ℝ] ℝ) (V := V) (W := W)
    (testPair A) (testPair B) (fun j => testPair (D j)) ν hf hg hb

set_option maxHeartbeats 500000 in
theorem velocityRHS_memLp (l : VelocityInterpolation Ω K) (ν : ℝ)
    {μ : Measure ℝ} {F : ℝ → H Ω} {w : ℝ → X Ω} {E : ℝ}
    (hw : MemLp w 2 μ) (hf : MemLp F 2 μ) (he : ∀ᵐ t ∂μ, ‖val Ω (w t)‖ ≤ E) :
    MemLp (velocityRHS l ν F w) 2 μ := by
  have hc := (curl Ω).comp_memLp' hw
  have hs (j : Fin 2) : MemLp (fun t => l.row j (w t) (w t)) 2 μ := by
    apply hc.of_le_mul (c := K * E)
      ((l.continuous_stress j).comp_aestronglyMeasurable hw.aestronglyMeasurable)
    exact he.mono fun t ht => l.stress_estimate j (w t) ht
  exact paired_memLp (val Ω) (curl Ω) (testDerivative Ω) ν
    (b := fun j t => l.row j (w t) (w t)) hf hc hs

local notation "τ" => volume.restrict (Icc (0:ℝ) T)
variable {h : Domain Ω Γ} {m : DirichletModes Ω} {l : VelocityInterpolation Ω K}
  {x : H Ω} {F : ℝ → H Ω} {w : Lp (X Ω) 2 (volume.restrict (Icc (0:ℝ) T))}

theorem ModalVelocity.rhs_memLp (hf : MemLp F 2 τ)
    (H : ModalVelocity h m l ν x (hf.toLp F) w) :
    MemLp (velocityRHS l ν F w) 2 τ := by
  obtain ⟨hw,_⟩ := H.2
  exact velocityRHS_memLp l ν (Lp.memLp w) hf hw

set_option maxHeartbeats 1200000 in
theorem ModalVelocity.equations (hf : MemLp F 2 τ)
    (H : ModalVelocity h m l ν x (hf.toLp F) w) (i : m.ι) :
    ∀ᵐ t ∂τ, ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ = ⟪(m.velocity i).val,x⟫_ℝ +
      ∫ r in (0:ℝ)..t, velocityRHS l ν F w r (h.modeJet m i) := by
  obtain ⟨hw,he⟩ := H.2
  have hr : ⇑(h.modalRHS m l ν (hf.toLp F) i w hw) =ᵐ[τ]
      fun t => velocityRHS l ν F w t (h.modeJet m i) := by
    filter_upwards [h.modalRHS_ae m l ν (hf.toLp F) i w hw, hf.coeFn_toLp] with t ht ht'
    rw [ht,ht',velocityRHS_apply,h.modeJet_val]
    abel
  have hc : ⇑(m.timeCoefficient i w) =ᵐ[τ] fun t => ⟪(m.velocity i).val,val Ω (w t)⟫_ℝ := by
    filter_upwards [(innerSL ℝ (m.velocity i).val).coeFn_compLpL ((val Ω).compLpL 2 τ w),
      (val Ω).coeFn_compLpL w] with t ht hv
    rw [DirichletModes.timeCoefficient,ht,hv]
    rfl
  filter_upwards [he i,hc,ae_restrict_mem measurableSet_Icc] with t ht hc' ht'
  rw [← hc',ht]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  apply hr.filter_mono
  apply ae_mono
  apply Measure.restrict_mono_set
  rw [uIoc_of_le ht'.1]
  exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht'.2)

end LocalizedBoundary
