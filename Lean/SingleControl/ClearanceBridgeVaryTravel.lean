module
public import SingleControl.ClearanceBridgeVaryGuard
public import SingleControl.ClearanceBridgeVaryPair

/-! # Uniform schedules without identifying different travel times -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Vary
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open SingleControl.Reversal SingleControl.Cone.Transition

open SingleControl.Reset
variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}

open SingleControl.Chart Metric

variable {E H₀ : Set Plane} {η r L : ℝ}

variable {A : Type} {S : A → ℝ} {C : A → Set Plane} {lo hi : ℝ}

theorem width_mono {n : ℕ} (h : 0 < lo) (he : lo ≤ hi) : width lo n ≤ width hi n :=
  Real.rpow_le_rpow (div_nonneg (div_nonneg h.le gain_pos.le) (Nat.cast_nonneg n))
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right he gain_pos.le)
      (Nat.cast_nonneg n)) (by positivity)

variable {G' J' : ℝ → RunLeg Ω}

theorem UniformPair.transport (h : UniformPair Y Z G' J' E)
    (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hw : E ⊆ frontier Ω) (hne : E.Nonempty)
    (hc : IsCompact (⋃ i, Icc (0:ℝ) (S i) ×ˢ C i)) (hh' : IsClosed H₀) (hi' : H₀ ⊆ Ω)
    (hp : ∀ i, ∀ t ∈ Icc (0:ℝ) (S i), ∀ x ∈ C i, Z.Φ t x ∉ E)
    (hlo : 0 < lo) (hh : lo ≤ hi) (hS : ∀ i, S i ∈ Icc lo hi) (hP : IsCompact P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hM : 0 ≤ M) (N L : ℝ) (hη : 0 < η) (hι : 0 < ι) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ width hi n < ι ∧
      ∃ ds, List.length ds = n ∧ Valid ds ∧ Ends a ds < b ∧
        ∃ M' ≥ M, ∀ i, Transports (G' (width (S i) n)) (J' (width (S i) n)) P a ds (C i) H₀ (Z.Φ (-S i))
          r M M' N L η := by
  obtain ⟨R,U,hU,hEU,r₀,hr₀,d,hd,hΩ,hg⟩ := guards Y Z dom hz he hw hne hc hh' hi' hp
  obtain ⟨K,hK,hk⟩ := label_lipschitz Y Z hi R
  have hr' := lt_min hr₀ hr
  obtain ⟨θ,hθ,hm⟩ := choose_mesh (hlo.trans_le hh) hr' hd hη K L
  have h₁ := (width_right (hlo.trans_le hh)).eventually (h R hΩ U hU hEU d hd θ hθ)
  filter_upwards [hm,h₁,eventually_gt_atTop 0,(width_zero hi).eventually (gt_mem_nhds hι)] with n hn hs hn₀ hσ
  have h₀ := hs _ (width_pos hlo hn₀)
  obtain ⟨ds,hlen,hval,hend,M',hm',h'⟩ := schedules (width_mono hlo hh) dom hP ha hab hb h₀.1 h₀.2 n hM N
  refine ⟨hn₀,hσ,ds,hlen,hval,hend,M',hm',?_⟩
  intro i
  have he := hlo.trans_le (hS i).1
  have hw : width (S i) n ∈ Icc (width lo n) (width hi n) :=
    ⟨width_mono hlo (hS i).1,width_mono he (hS i).2⟩
  have hn' : Reversal.Mesh (S i) (min r₀ r) d K L (width (S i) n) (θ * width hi n ^ 3) η n := by
    refine ⟨width_pos he hn₀,hw.2.trans hn.narrow,hw.2.trans hn.unit,
      hn.positive,hn.clearance,?_,hn.reserve,hn.energy,hn.uniform⟩
    rw [← mul_assoc,calibration he hn₀,div_mul_cancel₀ _ gain_pos.ne']
  have hg' : Guard Y Z Ω (frontier Ω ∩ U) (C i) H₀ (S i) R (min r₀ r) d :=
    ⟨hΩ,fun t ht x hx s hs' => (hg i).2 t ht x (thickening_mono (min_le_left _ _) (C i) hx)
      s ⟨hs'.1,hs'.2.trans (min_le_left _ _)⟩⟩
  intro F hf x hx
  obtain ⟨h₀,hz'⟩ := h' _ hw F hf x hx
  refine ⟨h₀,?_⟩
  intro z hz₀ f hsample B ε hε hx'
  exact (hz' z hz₀).read hg' ⟨hK,fun t ht => hk t (Icc_subset_Icc_right (hS i).2 ht)⟩ hsample hn' hε
    (hx'.restrict (thickening_mono (min_le_right _ _) (C i)))

end SingleControl.ClearanceBridge.Vary
