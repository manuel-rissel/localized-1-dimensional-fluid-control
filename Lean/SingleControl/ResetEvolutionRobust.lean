module
public import SingleControl.ResetEvolutionRun

/-! # Uniform error tolerances for a finite sequence of averages -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {n : ℕ} {ε : ℝ} {D : Set (Data Ω b)}

/-- A single tolerance for the finitely many velocity errors works over
the entire compact data set. Each error is measured relative to the
average of the incident state of the perturbed experiment. -/
theorem robust_averages (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hc : IsCompact D) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ η > 0, ∀ p ∈ D, ∀ E : Errors Ω n,
      (∀ i, ‖E i‖ < η) →
      (∃ q, Run dom ν a ((b-a)/n) (unit dom) p E n q) ∧
      ∀ q, Run dom ν a ((b-a)/n) (unit dom) p E n q → ‖q‖ < ε := by
  obtain ⟨B,_,h⟩ := exact_averages dom hν ha hab hc hε
  filter_upwards [h] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.1
  have hd := div_pos (sub_pos.mpr hab) hn'
  have ht : a + (n:ℝ)*((b-a)/n) ≤ b := by rw [mul_div_cancel₀ _ hn'.ne',add_sub_cancel]
  obtain ⟨Z,hZ⟩ := run_continuous dom hν ha hd (unit dom) (le_refl n) ht
  let U := {r : Data Ω b × Errors Ω n | ‖Z r‖ < ε}
  have ho : IsOpen U := isOpen_lt Z.continuous.norm continuous_const
  have hs : D ×ˢ ({0} : Set (Errors Ω n)) ⊆ U := by
    rintro ⟨p,E⟩ ⟨hp,hE⟩
    change E = 0 at hE
    subst E
    obtain ⟨z,hz,hq⟩ := run_experiment dom hν ha hab B hn.1 (hZ (p,0)).1
    change ‖Z (p,0)‖ < ε
    rw [← hq]
    exact (hn.2 p hp).2 z hz
  obtain ⟨V,W,_,hw,hV,hW,hU⟩ := generalized_tube_lemma hc isCompact_singleton ho hs
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨hn.1,η,hη,?_⟩
  intro p hp E hE
  refine ⟨⟨_,(hZ (p,E)).1⟩,fun q hq => ?_⟩
  rw [(hZ (p,E)).2 q hq]
  exact hU (show (p,E) ∈ V ×ˢ W from ⟨hV hp,hη' (by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hη]
    exact hE)⟩)

/-- At a fixed grid point, compact incoming data and continuous prior
velocity errors give a compact family of incident vorticities. -/
theorem compact_incident (dom : Domain Ω Γ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hc : IsCompact D) (hn : 0 < n) {k : ℕ} (hk : k ≤ n)
    {E : Data Ω b → Errors Ω n} (hE : ContinuousOn E D) :
    IsCompact {q : Scalar Ω | ∃ p ∈ D, Run dom ν a ((b-a)/n) (unit dom) p (E p) k q} := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd := div_pos (sub_pos.mpr hab) hn'
  have ht : a + (k:ℝ)*((b-a)/n) ≤ b := by
    refine (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd.le) a).trans ?_
    rw [mul_div_cancel₀ _ hn'.ne',add_sub_cancel]
  obtain ⟨Z,hZ⟩ := run_continuous dom hν ha hd (unit dom) hk ht
  let f := fun p => Z (p,E p)
  have hf : ContinuousOn f D := Z.continuous.comp_continuousOn (continuousOn_id.prodMk hE)
  convert hc.image_of_continuousOn hf using 1
  ext q
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨p,hp,((hZ (p,E p)).2 q hq).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(hZ (p,E p)).1⟩

end SingleControl.Reset
