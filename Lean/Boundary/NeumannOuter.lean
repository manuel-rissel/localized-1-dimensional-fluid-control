module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.Neumann

/-!
# Constancy on the complementary arc

The reciprocal coordinate makes the exterior arc a finite interval.
At each interior label the logarithmic sources are a positive distance
away, so the normal derivative tends to zero as the height vanishes.
Orthogonality of the two coordinate derivatives turns this into the
vanishing of the tangential derivative of the stream function.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H ψ : Plane → ℝ}
  {F : Plane → Plane} {s : ℝ → ℝ}

theorem Representation.zero_normal (h : Representation c H F s)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hgrad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    {a δ : ℝ} (hδ : 0 < δ) (hdist : ∀ y ∈ gates, δ ≤ |s y-a|) :
    Transit.dot (Extension.field ψ (F (a,0))) (fderiv ℝ F (a,0) (0,1)) = 0 := by
  let Z := Extension.field ψ
  let L (p : Plane) :=
    Real.pi * Transit.dot (Z (F p)) (fderiv ℝ F p (0,1))
  have hc : Continuous L := by
    have hZ : Continuous Z := (Extension.field_smooth hψ).continuous
    have hD := h.smooth.continuous_fderiv (by simp)
    have hf := h.smooth.continuous
    unfold L Transit.dot
    fun_prop
  have he (b : ℝ) (hb : 0 < b) :
      L (a,b) = ∫ y, slope s a b 0 1 y := by
    have hp := subset_closure (h.domain.mapsTo (show (a,b) ∈ upper from hb))
    have hd := (h.derivative (fun x hx => (hgrad x hx).differentiableAt) a b hb 0 1).2
    rw [fderiv_comp _ (hgrad _ hp).differentiableAt (h.smooth.differentiable (by simp) _),
      (hgrad _ hp).fderiv] at hd
    exact hd
  have hlim : Tendsto (fun b => L (a,b)) (𝓝[>] (0:ℝ)) (𝓝 (L (a,0))) :=
    hc.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
  have hz : Tendsto (fun b => (∫ y, |flux y|) * (b / δ^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∫ y, |flux y|)).mul
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).div_const (δ^2))
  have ht : ‖L (a,0)‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim.norm hz
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 0 < b at hb
    rw [he b hb,← integral_mul_const]
    apply norm_integral_le_of_norm_le (flux_integrable.abs.mul_const _)
    refine Eventually.of_forall ?_
    intro y
    by_cases hy : y ∈ gates
    · have hle : δ^2 ≤ (s y-a)^2+b^2 :=
        (pow_le_pow_left₀ hδ.le (hdist y hy) 2).trans
          (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
      have hn : 0 < (s y-a)^2+b^2 := by positivity
      simp only [slope,mul_zero,mul_one,zero_sub,Real.norm_eq_abs,abs_mul,abs_div,
        abs_neg,abs_of_pos hb,abs_of_pos hn]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hb.le (by positivity) hle)
        (abs_nonneg _)
    simp [slope,off_gates hy]
  exact (mul_eq_zero.mp (norm_le_zero_iff.mp ht)).resolve_left Real.pi_pos.ne'

theorem Representation.stream_deriv_zero (h : Representation c H F s)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hgrad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    {a δ : ℝ} (hδ : 0 < δ) (hdist : ∀ y ∈ gates, δ ≤ |s y-a|)
    (ho : ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ F (a,0) (0,1) =
      r • Transit.turn (fderiv ℝ F (a,0) (1,0))) :
    HasDerivAt (fun u => ψ (F (u,0))) 0 a := by
  have hz := h.zero_normal hψ hgrad hδ hdist
  obtain ⟨r,hr,ho⟩ := ho
  rw [ho,map_smul,smul_eq_mul] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left hr
  have hF := (h.smooth.differentiable (by simp) (a,0)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (0:ℝ)))
  apply ((hψ.differentiable (by simp) (F (a,0))).hasFDerivAt.comp_hasDerivAt a hF).congr_deriv
  rw [FlowAnalysis.PhysicalStress.clm_apply_coordinates]
  simp [Extension.field,Transit.turn,Transit.dot] at hz'
  simp only [smul_eq_mul]
  linarith


namespace LogChart

variable (d : LogChart c H)

def leftLabel : ℝ := 1 / (d.s 1 - d.k)
def rightLabel : ℝ := 1 / (d.s 4 - d.k)

theorem end_signs : d.s 1 < d.k ∧ d.k < d.s 4 :=
  ⟨(d.increasing (by norm_num) (by norm_num) (by norm_num : (1:ℝ) < 2)).trans d.gap.1,
    d.gap.2.trans (d.increasing (by norm_num) (by norm_num) (by norm_num : (3:ℝ) < 4))⟩

theorem gap_at {a : ℝ} (ha : a ∈ Ioo d.leftLabel d.rightLabel) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ gates, δ ≤ |reciprocal d.s d.k y - a| := by
  have hl := (order_outside d.increasing d.gap (a := d.s 1) (Or.inl le_rfl)).2
  have hr := (order_outside d.increasing d.gap (a := d.s 4) (Or.inr le_rfl)).2
  refine ⟨min (a - d.leftLabel) (d.rightLabel - a),
    lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2),?_⟩
  intro y hy
  rcases hy with hy|hy
  · apply (min_le_left _ _).trans
    have h : reciprocal d.s d.k y < d.leftLabel := hl.1 y hy
    linarith [neg_le_abs (reciprocal d.s d.k y - a)]
  apply (min_le_right _ _).trans
  have h : d.rightLabel < reciprocal d.s d.k y := hr.2 y hy
  linarith [le_abs_self (reciprocal d.s d.k y - a)]

/-- Compatibility on the whole controlled segment and orthogonality
in the reciprocal chart. These properties concern only the geometry. -/
structure Compatible : Prop where
  segment : ∀ y ∈ Icc (1:ℝ) 4, d.F (d.s y,0) = c.ξ y
  axes : ∀ a ∈ Ioo d.leftLabel d.rightLabel, ∃ r : ℝ, r ≠ 0 ∧
    fderiv ℝ d.G (a,0) (0,1) = r • Transit.turn (fderiv ℝ d.G (a,0) (1,0))

theorem outer_coordinates (h : d.Compatible) {x : Plane} (hx : x ∈ frontier Ω)
    (hout : x ∉ c.ξ '' Ioo 1 4) :
    ∃ a ∈ Icc d.leftLabel d.rightLabel, d.G (a,0) = x := by
  have hx' : x ∉ Ω := fun h => hx.2 (by rw [d.isOpen.interior_eq]; exact h)
  have hl : d.leftLabel < 0 := one_div_neg.mpr (sub_neg.mpr d.end_signs.1)
  have hr : 0 < d.rightLabel := one_div_pos.mpr (sub_pos.mpr d.end_signs.2)
  rcases wall_covered d.domain d.second_chart.domain d.regular.continuous d.pole.continuous
      d.overlap hx hx' with ⟨a,ha⟩|he
  · have outside : a ≤ d.s 1 ∨ d.s 4 ≤ a := by
      by_contra! hi
      obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 4)
        d.labels.continuousOn hi
      exact hout ⟨y,hy,(h.segment y (Ioo_subset_Icc_self hy)).symm.trans (by rw [ey,ha])⟩
    have hn := (order_outside d.increasing d.gap outside).1
    refine ⟨1/(a-d.k),?_,?_⟩
    · rcases outside with ha | ha
      · have ha' : a < d.k := ha.trans_lt d.end_signs.1
        refine ⟨?_,(one_div_neg.mpr (sub_neg.mpr ha')).le.trans hr.le⟩
        rcases ha.eq_or_lt with e | e
        · rw [e]; exact le_rfl
        exact (one_div_lt_one_div_of_neg_of_lt (sub_neg.mpr d.end_signs.1)
          (sub_lt_sub_right e _)).le
      have ha' : d.k < a := d.end_signs.2.trans_le ha
      exact ⟨hl.le.trans (one_div_pos.mpr (sub_pos.mpr ha')).le,
        one_div_le_one_div_of_le (sub_pos.mpr d.end_signs.2) (sub_le_sub_right ha _)⟩
    rw [d.overlap _ le_rfl (fun e => one_div_ne_zero (sub_ne_zero.mpr hn)
      (congrArg Prod.fst e)),reciprocal_real hn,ha]
  exact ⟨0,⟨hl.le,hr.le⟩,he⟩

theorem outer (h : d.Compatible) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hgrad : ∀ x ∈ closure Ω, HasFDerivAt H (Transit.dot (Extension.field ψ x)) x)
    (x : Plane) (hx : x ∈ frontier Ω) (hout : x ∉ c.ξ '' Ioo 1 4) :
    ψ x = ψ (c.ξ 1) := by
  obtain ⟨a,ha,rfl⟩ := d.outer_coordinates h hx hout
  have he : d.G (d.leftLabel,0) = c.ξ 1 := by
    have hl : d.leftLabel < 0 := one_div_neg.mpr (sub_neg.mpr d.end_signs.1)
    rw [d.overlap _ le_rfl (fun e => hl.ne (congrArg Prod.fst e)),
      leftLabel,reciprocal_real d.end_signs.1.ne,h.segment 1 (by norm_num)]
  rw [← he]
  rcases ha.1.eq_or_lt with e|hlt
  · rw [e]
  have hc : Continuous (fun u : ℝ => ψ (d.G (u,0))) :=
    hψ.continuous.comp (d.pole.continuous.comp (continuous_id.prodMk continuous_const))
  have hd (t : ℝ) (ht : t ∈ Ioo d.leftLabel a) :
      HasDerivAt (fun u => ψ (d.G (u,0))) 0 t := by
    have hu : t ∈ Ioo d.leftLabel d.rightLabel := ⟨ht.1,ht.2.trans_le ha.2⟩
    obtain ⟨δ,hδ,hsep⟩ := d.gap_at hu
    exact d.second_chart.stream_deriv_zero hψ hgrad hδ hsep (h.axes t hu)
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ hlt hc.continuousOn hd
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_pos.mpr hlt).ne')

end LogChart


end LocalizedBoundary.HalfPlane
