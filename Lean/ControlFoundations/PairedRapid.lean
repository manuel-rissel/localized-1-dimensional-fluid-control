module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.PairedReference
public import ControlFoundations.ForcedSpace

/-!
# Rapid changes in the presence of an arbitrary prescribed force

The leading bound on the smooth comparison states is independent of
the desired approximation tolerance. The comparison solutions can
otherwise depend on this tolerance and need not form a continuous
family. Their applied forces vary continuously over the parameters.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.PairedRapid

open Set Filter Families PairedReference ForcedSpace ForcedEvolution
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalForcedReference DerivativeEnergyNorm HigherEnergyEvolution
open ForcedStability
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {m : ℕ} {ν : ℝ}

theorem rate_bound (m : ℕ) (hν : 0 < ν) {B δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    rate m ν (B/δ+1) * δ ≤ rate m ν (B+1) := by
  have hB : (B/δ+1)*δ ≤ B+1 := by
    rw [add_mul,div_mul_cancel₀ _ hδ.ne',one_mul]
    exact add_le_add le_rfl hδ₁
  have hbg := mul_le_mul_of_nonneg_left hB (backgroundCoefficient_nonneg m zero_le_one)
  have hc := mul_le_of_le_one_right (add_nonneg (selfRate_nonneg m hν) hν.le) hδ₁
  unfold rate backgroundCoefficient at *
  linarith

theorem tolerances (m : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ u > 0, ∃ R ≤ (1:ℝ)/2, η < ε - Real.sqrt R ∧
      (comparisonConstant m * (η+η))^2 < u ∧ (u+η)*Real.exp C < R := by
  let R := min ((ε/2)^2) (1/2)
  have hR : 0 < R := lt_min (by positivity) (by norm_num)
  have hsmall : 0 < ε - Real.sqrt R := by
    have h : Real.sqrt R ≤ ε/2 := Real.sqrt_le_iff.mpr ⟨by positivity,min_le_left _ _⟩
    linarith
  let f := fun η => ((comparisonConstant m * (η+η))^2 + η + η)*Real.exp C
  have hc : Continuous f := by unfold f; fun_prop
  have hf : ∀ᶠ η : ℝ in 𝓝[>] 0, f η < R :=
    nhdsWithin_le_nhds ((hc.tendsto 0).eventually (Iio_mem_nhds (by simpa [f] using hR)))
  have hs : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ε - Real.sqrt R :=
    nhdsWithin_le_nhds (Iio_mem_nhds hsmall)
  obtain ⟨η,hη,hη',h⟩ := (eventually_mem_nhdsWithin.and (hs.and hf)).exists
  have hp : 0 < η := hη
  exact ⟨η,hp,_,add_pos_of_nonneg_of_pos (sq_nonneg _) hp,R,min_le_right _ _,
    hη',lt_add_of_pos_right _ hp,h⟩

set_option maxHeartbeats 850000 in
theorem relates (e : Evolution C(K,phase m)) (hν : 0 < ν) (hm : 1 ≤ m)
    (D : SmoothFreeEvolution.Data ν) (Q : ℝ → ℝ) (H : Model e hν D Q)
    (U Y : C(K,phase m)) (B : ℝ) (hB : 0 ≤ B)
    (hR : ∀ ε > 0, ∃ ρ > 0, ∀ δ : ℝ, 0 < δ → δ < ρ → ∃ v : K → Reference ν δ,
      (∀ p, ∀ t ∈ Icc (0:ℝ) δ, δ * ‖realize (m+3) ((v p).state t)‖ ≤ B) ∧
      (∀ p, dist (U p).val (realize m ((v p).state 0)) < ε) ∧
      (∀ p, dist (Y p).val (realize m ((v p).state δ)) < ε) ∧
      Continuous (fun z : K × Icc (0:ℝ) δ => realize m (field (v z.1).force z.2)) ∧
      Jumps e (fun W p => (W p).val) v) : e.Relates U Y := by
  intro ε hε
  obtain ⟨η,hη,u,hu,R,hhalf,hηε,hcmp,hsmall⟩ := tolerances m (rate m ν (B+1)) hε
  obtain ⟨ρ,hρ,h⟩ := hR η hη
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous H.cont) η hη
  refine ⟨min η (min ρ (min d 1)),lt_min hη (lt_min hρ (lt_min hd zero_lt_one)),?_⟩
  intro a b ha hb hab hlen X hX
  let δ := b-a
  have hδ : 0 < δ := sub_pos.mpr hab
  have he : a+δ = b := add_sub_cancel _ _
  rw [lt_min_iff,lt_min_iff,lt_min_iff] at hlen
  have hX' := (ContinuousMap.dist_lt_iff hη).mp (hX.trans_le (min_le_left _ _))
  have hQ : Q (a+δ) - Q a < η := by
    rw [he]
    have hw := hd' b ⟨ha.trans hab.le,hb⟩ a ⟨ha,hab.le.trans hb⟩
      (by rw [Real.dist_eq,abs_of_pos hδ]; exact hlen.2.2.1)
    rw [Real.dist_eq] at hw
    exact (le_abs_self _).trans_lt hw
  obtain ⟨v,hhigh,h₀,h₁,hf,hj⟩ := h δ hδ hlen.2.1
  have hinit (p : K) : energyNorm m ((X p).val - realize m ((v p).state 0))^2 < u := by
    have hnear : dist (X p).val (realize m ((v p).state 0)) < η+η :=
      (dist_triangle _ (U p).val _).trans_lt (add_lt_add (hX' p) (h₀ p))
    rw [dist_eq_norm] at hnear
    exact (pow_le_pow_left₀ (energyNorm_nonneg _ _) ((energyNorm_le _ _).trans
      (mul_le_mul_of_nonneg_left hnear.le (comparisonConstant_nonneg _))) 2).trans_lt hcmp
  have hM := div_nonneg hB hδ.le
  have hcost : (u + (Q (a+δ) - Q a)) * Real.exp (rate m ν (B/δ+1)*δ) < R :=
    ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hQ.le) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (rate_bound m hν hδ hlen.2.2.2.le))
        (add_nonneg hu.le hη.le))).trans_lt hsmall
  have hhigh' : ∀ p, ∀ t ∈ Icc (0:ℝ) δ, ‖realize (m+3) ((v p).state t)‖ ≤ B/δ :=
    fun p t ht => (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact hhigh p t ht)
  obtain ⟨Z,hZ,hclose⟩ := replacement e (fun W p => (W p).val) D Q _ hν hm
    (rate_nonneg m hν (add_nonneg hM zero_le_one)) H.mono (fun W p => H.real (W p))
    (continuous_subtype_val.comp continuous_eval) (H.free _ hM) ha (he.le.trans hb) hδ
    v hhigh' hf Y (fun p => (h₁ p).trans hηε) hj X hu hinit hcost hhalf
  rw [he] at hZ
  exact ⟨Z,hZ,(ContinuousMap.dist_lt_iff hε).mpr (fun p => by
    rw [Subtype.dist_eq,dist_eq_norm]
    exact hclose p)⟩

end ControlFoundations.PairedRapid
