module
public import SingleControl.Theorems.CalibrationPacket

/-! # A quadratic moment bound for the combined transported packet -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Pulse
open scoped ENNReal InnerProductSpace ContDiff

variable {ι : Type} [Fintype ι] {L δ σ : ℝ} {A E Γ : Set Plane} {f : Frame L}
  {ξ : Plane → ℝ} {B M K A₀ θ r R : ℝ} {ψ : ι → ℝ → ℝ}
  {dom : Domain (interior A) Γ} {tube : Tube f A E δ}
  {c : Arcs (interior A) Γ} {y : ι → Cone.Rough.BoundaryData c}


private theorem weighted_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hp : MemLp φ 2 μ) (z : ι → Lp ℝ 2 μ) (d : ι → ℝ) :
    (∫ x, φ x * (∑ i, d i • z i) x ∂μ) =
      ∑ i, d i * ∫ x, φ x * z i x ∂μ := by
  have he (w : Lp ℝ 2 μ) : (∫ x, φ x * w x ∂μ) = ⟪w,hp.toLp φ⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx]
    rfl
  simp only [he,sum_inner,real_inner_smul_left]

/-- The correction for each profile is independent of the Dirichlet test.
For the list, the remainder is bounded by the same constant times the
sum of the absolute amplitudes and the square of the time step. -/
theorem joint_moment (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hξ : ContDiff ℝ ∞ ξ) (hw : ∀ x ∈ frontier A, ξ x = 0)
    (M K : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 < R) (hA : 0 < A₀) :
    ∃ C ≥ 0, ∀ {ι : Type} [Fintype ι] {ψ : ι → ℝ → ℝ}
      {θ h : ℝ} {z : ι → Scalar (interior A)} {w Ψ : ι → Wall L},
      (∀ i, Delivered f A E δ B M K A₀ θ r R h (ψ i) (z i) (w i)) →
      (∀ i, ⇑(Ψ i) =ᵐ[volume.restrict (Ico (0:ℝ) L)] ψ i) →
      ∀ d : ι → ℝ,
        |(∫ x in interior A, ξ x * (∑ i, d i • z i) x) +
          h * (∫ s in Ico (0:ℝ) L, f.normal ξ s * (∑ i, d i • (Ψ i + w i)) s)| ≤
          (∑ i, |d i|) * (C*h^2) := by
  obtain ⟨C,hC,hc⟩ := calibrated tube hξ
    (fun s => hw _ (by rw [tube.wall]; exact mem_range_self _)) M K hB hr hR hA
  refine ⟨C,hC,?_⟩
  intro ι _ ψ θ h z w Ψ hd hΨ d
  have hn : MemLp (f.normal ξ) 2 (volume.restrict (Ico (0:ℝ) L)) :=
    (Lp.memLp _).ae_eq (readNormal_test tube dom hξ hw)
  rw [weighted_integral (interior_lp tube.compact hξ.continuous.continuousOn),
    weighted_integral hn (fun i => Ψ i + w i),Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨ι,_,ℓ,ρ,e,d',v,a,b,p,Y,W,S,D,F,κ₀,φ,q,g,P,m,hh,he,st,hm,hq,ha⟩ := hd i
  have hj := hc P m hh he g
  have ht : (∫ s in Ico (0:ℝ) L, f.normal ξ s * (Ψ i + w i) s) =
      ∫ s in Ico (0:ℝ) L, f.normal ξ s * (ψ i s + correction f S F W δ e g s) := by
    apply integral_congr_ae
    filter_upwards [hΨ i,ha,Lp.coeFn_add (Ψ i) (w i)] with s hs hs' hx
    rw [hx,Pi.add_apply,hs,hs']
  rw [mul_left_comm h,← mul_add,abs_mul,ht,P.transported st hm hq hξ.continuous]
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)

theorem essentialBall_weighted {C : ℝ} {w : ι → Wall L}
    (hw : ∀ i, w i ∈ essentialBall L C) (d : ι → ℝ) :
    (∑ i, d i • w i) ∈ essentialBall L ((∑ i, |d i|) * C) := by
  have he : ∀ᵐ s ∂volume.restrict (Ico (0:ℝ) L), ∀ i, |(d i • w i) s| ≤ |d i| * C := by
    refine ae_all_iff.mpr fun i => ?_
    have h : ∀ᵐ s ∂volume.restrict (Ico (0:ℝ) L), |w i s| ≤ C := hw i
    filter_upwards [h,Lp.coeFn_smul (d i) (w i)] with s hs hs'
    rw [hs',Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  unfold essentialBall
  simp only [mem_ofPred_eq]
  filter_upwards [he,Lp.coeFn_finsetSum Finset.univ (fun i => d i • w i)] with s hs he
  rw [he,Finset.sum_apply,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hs i)

end SingleControl.Calibration
