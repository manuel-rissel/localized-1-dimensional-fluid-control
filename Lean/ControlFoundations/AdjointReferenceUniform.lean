module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ReferenceStability
public import ControlFoundations.SmoothFamilyPulse

/-!
# Uniform terminal convergence with a common smooth starting point

Forces may grow as the duration shrinks. The argument uses a uniform
integral bound on their differences and a scaled high-order bound at each
comparison point. A finite cover in amplitude and terminal velocity makes
one duration threshold valid throughout the compact parameter space.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointReference

open Set Filter MeasureTheory FlowAnalysis RealSmoothSobolev TorusSobolev
open PhysicalForcedReference ReferenceStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

theorem uniform_endpoint {K : Type*} [TopologicalSpace K] [CompactSpace K] {ν : ℝ}
    (hν : 0 < ν) (m : ℕ) (hm : 4 ≤ m)
    (R : K → (δ : ℝ) → Reference ν δ) (B : ℝ) (hB : 0 ≤ B)
    (hinit : ∀ p q δ, (R p δ).state 0 = (R q δ).state 0)
    (hhigh : ∀ p, ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ Icc 0 δ,
      δ * ‖realize (m+3) ((R p δ).state t)‖ ≤ B)
    (amp : C(K,ℝ)) (hforce : ∃ C > 0, ∀ p q δ, 0 < δ →
      (∫ t in Icc 0 δ, forceError m (R p δ) (R q δ) t) ≤ C * dist (amp p) (amp q))
    (F : K → Sobolev (m:ℝ)) (hF : Continuous F)
    (hl : ∀ p, Tendsto (fun δ => realize m ((R p δ).state δ)) (𝓝[>] 0) (𝓝 (F p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∀ p, ‖realize m ((R p δ).state δ) - F p‖ < ε := by
  have he := half_pos hε
  have hd := half_pos he
  obtain ⟨C,hC,hbound⟩ := hforce
  obtain ⟨η,hη,hs⟩ := stable m hm hν.le (B := B) (τ := 1) hd
  choose r hr hlocal using fun q => mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hhigh q).and (Metric.tendsto_nhds.mp (hl q) _ hd))
  let G : C(K,ℝ × Sobolev (m:ℝ)) := ⟨fun p => (amp p,F p),amp.continuous.prodMk hF⟩
  obtain ⟨ρ,hρ,hcover⟩ := SmoothFamily.common_radius G r hr (lt_min (div_pos hη hC) he)
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro δ hδ hδ' p
  obtain ⟨q,hq,hpq⟩ := hcover p
  have hq' := ((hδ'.trans_le (min_le_left _ _)).trans hq).trans (half_lt_self (hr q))
  obtain ⟨hb,hnear⟩ := hlocal q ⟨hδ,hq'⟩
  change dist (amp p,F p) (amp q,F q) < _ at hpq
  rw [Prod.dist_eq] at hpq
  have ha : dist (amp p) (amp q) < η / C :=
    (((le_max_left _ _).trans_lt hpq).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hf : dist (F p) (F q) < ε / 2 :=
    (((le_max_right _ _).trans_lt hpq).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hM : ∀ t ∈ Icc 0 δ, ‖realize (m+3) ((R q δ).state t)‖ ≤ B/δ := by
    intro t ht
    rw [le_div_iff₀ hδ,mul_comm]
    exact hb t ht
  have hclose := hs hδ (hδ'.le.trans (min_le_right _ _)) (div_nonneg hB hδ.le)
    (div_mul_cancel₀ B hδ.ne').le (R p δ) (R q δ) hM
    (by rw [hinit p q δ,sub_self,norm_zero]; exact hη)
    ((hbound p q δ hδ).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp ha))
  rw [← dist_eq_norm] at hclose ⊢
  have hh := (dist_triangle _ _ _).trans_lt ((add_lt_add hclose hnear).trans_eq (add_halves _))
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add hh hf).trans_eq (add_halves _))

end ControlFoundations.AdjointReference
