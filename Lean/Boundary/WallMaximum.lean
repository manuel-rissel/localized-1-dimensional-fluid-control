module
public import Boundary.PositiveEnergy
public import Boundary.PositiveGraph
public import Boundary.WallLinear

/-!
# Maximum principle at the energy level

On the set of positive excess the drift can be paired with the excess
itself. On the complement its test gradient vanishes. This yields the
transport cancellation even for velocities crossing the boundary.
-/
@[expose] public noncomputable section
namespace LocalizedBoundary
open Set Spatial MeasureTheory Filter
open scoped InnerProductSpace

variable {Ω Γ : Set Plane} {S κ : ℝ} {D : ℝ → Scalar Ω →L[ℝ] H Ω}
  {z : ℝ → Scalar Ω} {W : ℝ → H Ω} {f : ℝ → Plane → ℝ}

theorem DriftMultiplier.positive_cancel {B : Scalar Ω →L[ℝ] H Ω} (hb : DriftMultiplier B)
    {u : Scalar Ω} {P V : H Ω} (hp : DirichletGraph (Lp.posPart u) P)
    (he : ∀ᵐ x ∂volume.restrict Ω, P x = if 0 < u x then V x else 0) :
    ⟪P,B u⟫_ℝ = 0 := by
  refine Eq.trans ?_ (hb.cancel hp)
  obtain ⟨U,hU,_⟩ := hb
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,hU u,hU (Lp.posPart u),Lp.coeFn_posPart u] with x hx h₁ h₂ h₃
  rw [hx,h₁,h₂,h₃]
  split_ifs with h
  · rw [max_eq_left h.le]
  simp

theorem LiftGraph.positive_test {u : Scalar Ω} {V : H Ω} {g : Plane → ℝ}
    (p : LiftGraph u V g) (dom : Domain Ω Γ) (hwall : ∀ x ∈ frontier Ω, g x ≤ 0)
    {B : Scalar Ω →L[ℝ] H Ω} (hb : DriftMultiplier B) (hk : 0 ≤ κ) :
    ∃ P : H Ω, DirichletGraph (Lp.posPart u) P ∧ ‖P‖ ≤ ‖V‖ ∧
      ⟪P,B u - κ • V⟫_ℝ ≤ 0 := by
  obtain ⟨hf,r,G,hr,hu,hV⟩ := p
  obtain ⟨P,hp,he⟩ := positive_graph dom.isOpen dom.bounded hr hf hwall hu hV
  refine ⟨P,hp,Lp.norm_le_norm_of_ae_le ?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    split <;> simp
  rw [inner_sub_right,real_inner_smul_right,hb.positive_cancel hp he,sub_nonpos]
  apply mul_nonneg hk
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [he] with x hx
  rw [hx]
  split
  · exact real_inner_self_nonneg
  simp

/-- An additional flux can represent a scalar source. Its sign is only
required on the nonnegative excess test at the current time. -/
theorem maximum_with_source (dom : Domain Ω Γ) (hk : 0 ≤ κ) (hS : 0 ≤ S)
    {A : ℝ → H Ω} (hm : MemLp A 2 (volume.restrict (Icc 0 S)))
    (hw : WeakFlux S z A) (hz : ContinuousOn z (Icc 0 S))
    (hW : MemLp W 2 (volume.restrict (Icc 0 S)))
    (hg : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), LiftGraph (z t) (W t) (f t))
    (hd : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), DriftMultiplier (D t))
    (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ 0)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ x ∈ frontier Ω, f t x ≤ 0)
    (hs : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ P : H Ω,
      DirichletGraph (Lp.posPart (z t)) P → ⟪P,A t⟫_ℝ ≤ ⟪P,D t (z t) - κ • W t⟫_ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, z S x ≤ 0 := by
  refine hw.nonpositive hS hz hm hW ?_ hi
  filter_upwards [hg,hd,hb,hs] with t h h' hx hy
  obtain ⟨P,hP,hB,hc⟩ := h.positive_test dom hx h' hk
  exact ⟨P,hP,hB,(hy P hP).trans hc⟩

theorem WallPath.nonpositive (p : WallPath κ S D z W f) (dom : Domain Ω Γ)
    (hk : 0 ≤ κ) (hi : ∀ᵐ x ∂volume.restrict Ω, z 0 x ≤ 0)
    (hb : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) S), ∀ x ∈ frontier Ω, f t x ≤ 0)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ∀ᵐ x ∂volume.restrict Ω, z t x ≤ 0 := by
  have hl : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hμ := Measure.restrict_mono_set volume hl
  exact maximum_with_source dom hk ht.1 (p.flux.mono_measure hμ)
    (fun q u hu => p.equation q u (hl hu)) (p.continuous.mono hl)
    (p.dissipation.mono_measure hμ) (ae_restrict_of_ae_restrict_of_subset hl p.gradient)
    (ae_restrict_of_ae_restrict_of_subset hl p.drift) hi
    (ae_restrict_of_ae_restrict_of_subset hl hb)
    (Eventually.of_forall fun _ _ _ => le_rfl)

end LocalizedBoundary
