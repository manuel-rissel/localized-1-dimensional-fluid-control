module
public import SingleControl.UniformReturnEarlier
public import SingleControl.EnergyPropagator

/-! Finite nets of test curls and common bounds for their translates. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}

variable {B : Set (Solenoidal Ω)} {ε : ℝ} {D Q : Data Ω}

theorem test_dense (dom : Domain Ω Γ) :
    DenseRange (fun q : TestSpace Ω => energy Ω (state dom (pack dom q))) := by
  have hv : DenseRange (fun q : TestSpace Ω => state dom (pack dom q)) := by
    apply (Seed.smoothCurl_dense dom).mono
    intro v hv
    exact ⟨⟨_,hv⟩,reconstruction_curl dom.curl_bijective v⟩
  exact (Energy.dense_energy dom).comp hv (energy Ω).continuous

theorem test_net (dom : Domain Ω Γ) (hB : IsCompact B) (hε : 0 < ε) :
    ∃ A : Set (Data Ω), IsCompact A ∧ A ⊆ valid dom ∧ ∀ x ∈ B,
      ∃ Q ∈ A, dist x (energy Ω (state dom Q)) < ε := by
  let U := fun q => Metric.ball (energy Ω (state dom (pack dom q))) ε
  have hc : B ⊆ ⋃ q, U q := by
    intro x _
    obtain ⟨q,hq⟩ := (test_dense dom).exists_dist_lt x hε
    exact mem_iUnion.mpr ⟨q,hq⟩
  obtain ⟨I,hI⟩ := hB.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hc
  refine ⟨_,(I.finite_toSet.image (pack dom)).isCompact,?_,fun x hx => ?_⟩
  · rintro Q ⟨q,_,rfl⟩
    exact pack_valid dom q
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hI hx)
  obtain ⟨hi,he⟩ := mem_iUnion.mp hq
  exact ⟨_,⟨q,hi,rfl⟩,he⟩

theorem growth_bound (k : VelocityInterpolation Ω K) (hl : 0 < l) (hν : l ≤ ν)
    {v : X Ω} (hv : ‖v‖ ≤ C) :
    Growth k ν (4 * K^2 / l * C^2) v := by
  intro z
  have hn := hl.trans_le hν
  refine (growth_h1 k hn v z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (sq_nonneg _)))
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hl hν)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)

theorem test_bounds (dom : Domain Ω Γ) {A : Set (Data Ω)} (hA : IsCompact A)
    (D : Data Ω) (l L M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q ∈ A, ∀ t : ℝ, |t| ≤ M → ∀ ν ∈ Icc l L,
      ‖state dom (Q + t • D)‖ ≤ C ∧
      ‖curlVelocity dom (drift ν (Q + t • D))‖ ≤ C := by
  let s := A ×ˢ Icc (-M) M ×ˢ Icc l L
  have hs : IsCompact s := hA.prod (isCompact_Icc.prod isCompact_Icc)
  let P := fun z : Data Ω × ℝ × ℝ => z.1 + z.2.1 • D
  have hp : Continuous P := continuous_fst.add (continuous_snd.fst.smul continuous_const)
  have hd : Continuous (fun z : Data Ω × ℝ × ℝ => drift z.2.2 (P z)) := by
    unfold drift
    fun_prop
  obtain ⟨N,hN⟩ := hs.exists_bound_of_continuousOn
    ((reconstruction dom.curl_bijective).continuous.comp hp.fst).continuousOn
  obtain ⟨J,hJ⟩ := hs.exists_bound_of_continuousOn
    ((curlVelocity dom).continuous.comp hd).continuousOn
  refine ⟨max (max N J) 0,le_max_right _ _,fun Q hQ t ht ν hν => ?_⟩
  have hz : (Q,t,ν) ∈ s := ⟨hQ,abs_le.mp ht,hν⟩
  exact ⟨(hN _ hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hJ _ hz).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

end Bounded
end SingleControl.UniformReturn
