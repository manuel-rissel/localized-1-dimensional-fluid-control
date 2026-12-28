module

public import SingleControl.Theorems.CountingTorus
public import SingleControl.Theorems.CountingPolynomial
public import SingleControl.TorusStress

/-! # Local densities for duals of the periodic scalar L² completion -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial FlowAnalysis ControlFoundations
open Planar.TorusCriterion Planar.Interior Shifts
open RealSmoothSobolev (realize)
open AdjointScalar (scalars encode)
open TorusSobolev (Sobolev)
open TorusStress (admissible Convections)
open Periodization (periodize)
open scoped Topology ContDiff InnerProductSpace
attribute [local irreducible] TorusSobolev.HasOrder
local notation "P" => (ℝ × ℝ)

variable {O D : Set P} {f g : P → ℝ}
  {m : ℕ} {E : Submodule ℝ (Sobolev (m:ℝ))}

/-- A periodic smooth scalar embedded in its L² completion. -/
def smoothImage : scalars →ₗ[ℝ] periodicL2 :=
  ((realize 0).comp encode).codRestrict periodicL2
    (fun q => ((realize 0).comp encode).range.le_topologicalClosure ⟨q,rfl⟩)

/-- The periodic extension of a compact smooth planar test. -/
def periodicTestOf (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : scalars :=
  ⟨periodize 1 g,Periodization.contDiff_periodize zero_lt_one hc hg,Periodization.periodize_shift 1 g⟩

/-- Local distributional representation on arbitrary open sets. -/
def Density (L : periodicL2 →L[ℝ] ℝ) (D : Set P) (f : P → ℝ) : Prop :=
  ∀ (g : P → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g), tsupport g ⊆ D →
    L (smoothImage (periodicTestOf hg hc)) = ∫ x, f x * g x

variable {L : periodicL2 →L[ℝ] ℝ}

/-- The Riesz density on a flat chart, extended by zero. -/
def chartDual (ho : Flat O) (L : periodicL2 →L[ℝ] ℝ) : Scalar O :=
  (InnerProductSpace.toDual ℝ (Scalar O)).symm (L.comp (extendChart ho))

theorem chart_pair (ho : Flat O) (L : periodicL2 →L[ℝ] ℝ) (q : Scalar O) :
    ⟪chartDual ho L,q⟫_ℝ = L (extendChart ho q) := by
  rw [chartDual,InnerProductSpace.toDual_symm_apply]
  rfl

theorem chart_density (ho : Flat O) (L : periodicL2 →L[ℝ] ℝ) :
    Density L O (O.indicator ⇑(chartDual ho L)) := by
  intro g hg hc hs
  have hm : MemLp g 2 (volume.restrict O) := hg.continuous.memLp_of_hasCompactSupport hc
  have hr : LocalizedBoundary.Represents (hm.toLp g) g := ⟨hg,hc,hs,hm.coeFn_toLp.symm⟩
  let q : TestSpace O := ⟨hm.toLp g,g,hr⟩
  have hq : periodicTest O q = periodicTestOf hg hc := by
    apply Subtype.ext
    change periodize 1 (representative O q) = periodize 1 g
    rw [(representative_represents q).unique hr]
  have he : smoothImage (periodicTestOf hg hc) = extendChart ho q.val := by
    rw [← hq,extendChart_test]
    rfl
  rw [he,← chart_pair,L2.inner_def]
  simp_rw [← Set.indicator_mul_left O (⇑(chartDual ho L)) g]
  rw [integral_indicator ho.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  change ⟪chartDual ho L x,hm.toLp g x⟫_ℝ = _
  rw [Real.inner_apply,hx,mul_comm]

theorem chart_integrable (ho : Flat O) (L : periodicL2 →L[ℝ] ℝ) :
    LocallyIntegrable (O.indicator ⇑(chartDual ho L)) volume :=
  ((memLp_indicator_iff_restrict ho.isOpen.measurableSet).mpr (Lp.memLp (chartDual ho L))
    ).locallyIntegrable (by norm_num)

theorem Density.congr (h : Density L D f) (he : f =ᵐ[volume.restrict D] g) :
    Density L D g := by
  intro b hb hc hs
  have hz (a : P → ℝ) (x : P) (hx : x ∉ D) : a x * b x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),mul_zero]
  rw [h b hb hc hs,← setIntegral_eq_integral_of_forall_compl_eq_zero (hz f),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz g)]
  exact integral_congr_ae (he.mono fun x hx => congrArg (· * b x) hx)

theorem Density.unique (h : Density L D f) (k : Density L O g)
    (hd : IsOpen D) (ho : IsOpen O) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) : f =ᵐ[volume.restrict (D ∩ O)] g := by
  have hz : ∀ᵐ x ∂volume, x ∈ D ∩ O → (f-g) x = 0 := by
    apply (hd.inter ho).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrableOn _)
    intro b hb hc hs
    have h₁ := h b hb hc (hs.trans inter_subset_left)
    have h₂ := k b hb hc (hs.trans inter_subset_right)
    have h₃ : Integrable (fun x => f x * b x) :=
      hf.integrable_smul_right_of_hasCompactSupport hb.continuous hc
    have h₄ : Integrable (fun x => g x * b x) :=
      hg.integrable_smul_right_of_hasCompactSupport hb.continuous hc
    simp only [Pi.sub_apply,smul_eq_mul,mul_comm (b _) _,sub_mul]
    rw [integral_sub h₃ h₄,← h₁,← h₂,sub_self]
  exact (ae_restrict_iff' (hd.inter ho).measurableSet).mpr
    (hz.mono fun _ hx hy => sub_eq_zero.mp (hx hy))

theorem saturated_density (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hL : ∀ f ∈ periodicVorticities hm E, L f = 0)
    {x : P} {r : ℝ} (hr : 0 < r) (hs : 2*r < 1) (hl : Convections E (disk x r)) :
    ∃ p : Four, Density L (disk x r) p.eval := by
  let ho := TorusStress.flat x hr hs
  obtain ⟨h₁,h₂,h₃⟩ := TorusStress.local_stresses hm hr hs hc x
  have hψ : chartDual ho L ∈ (admissible ho hm E)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro q hq
    rw [chart_pair]
    exact hL _ ((member_extendChart ho hm q).mpr hq)
  obtain ⟨p,hp⟩ := h₃.mp (h₂.mp (h₁.mp hl)) _ hψ
  refine ⟨p,(chart_density ho L).congr ?_⟩
  filter_upwards [hp,ae_restrict_mem ho.isOpen.measurableSet] with y hy h
  rw [Set.indicator_of_mem h,hy]

end SingleControl.Counting
