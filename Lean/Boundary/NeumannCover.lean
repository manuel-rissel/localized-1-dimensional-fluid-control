module

public import Boundary.NeumannDerivatives

/-!
# The two coordinate neighborhoods at the wall

The fixed pole is off the gates. Move it into the gap to see the other
closed arc in finite coordinates. Compact images of two rectangles cover
the closure, so no separate parametrization of the wall is assumed.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.HalfPlane
open Set MeasureTheory Spatial Filter
open scoped Topology

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {H : Plane → ℝ}
  {F G : Plane → Plane} {s : ℝ → ℝ} {k : ℝ}

lemma reciprocal_real {a k : ℝ} (h : a ≠ k) :
    invertAt k (1 / (a-k),0) = (a,0) := by
  have hn := sub_ne_zero.mpr h
  ext <;> simp [invertAt,affine,inversion]
  field_simp
  ring

lemma inside_rectangles (a b k : ℝ) (hb : 0 < b) :
    (a,b) ∈ Icc (k-1) (k+1) ×ˢ Icc 0 1 ∨
      ∃ z ∈ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1, 0 < z.2 ∧ invertAt k z = (a,b) := by
  let d := (a-k)^2 + b^2
  by_cases h : d ≤ 1
  · unfold d at h
    left
    exact ⟨⟨by dsimp; nlinarith [sq_nonneg b],by dsimp; nlinarith [sq_nonneg b]⟩,
      ⟨hb.le,by dsimp; nlinarith [sq_nonneg (a-k)]⟩⟩
  right
  have hd : 0 < d := by unfold d; positivity
  have h₁ : 1 < d := lt_of_not_ge h
  have h₂ : -d ≤ a-k ∧ a-k ≤ d := by
    have aux : (a-k)^2 ≤ d := le_add_of_nonneg_right (sq_nonneg _)
    constructor <;> nlinarith
  have h₃ : b ≤ d := by
    have aux : b^2 ≤ d := le_add_of_nonneg_left (sq_nonneg _)
    nlinarith
  refine ⟨((a-k)/d,b/d),⟨⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩,
    ⟨(div_pos hb hd).le,(div_le_iff₀ hd).mpr ?_⟩⟩,div_pos hb hd,?_⟩
  · simpa using h₂.1
  · simpa using h₂.2
  · simpa using h₃
  have e : ((a-k)/d)^2 + (b/d)^2 = 1/d := by
    field_simp
    rfl
  simp only [invertAt,affine,inversion,e,mul_one,one_div,div_inv_eq_mul,div_mul_cancel₀ _ hd.ne']
  exact Prod.ext (by dsimp; ring) rfl

lemma wall_covered (hf : BijOn F upper Ω) (hg : BijOn G upper Ω)
    (hF : Continuous F) (hG : Continuous G)
    (he : ∀ z : Plane, 0 ≤ z.2 → z ≠ 0 → G z = F (invertAt k z))
    {x : Plane} (hx : x ∈ frontier Ω) (hx' : x ∉ Ω) :
    (∃ a : ℝ, F (a,0) = x) ∨ G (0,0) = x := by
  let A := Icc (k-1) (k+1) ×ˢ Icc (0:ℝ) 1
  let B := Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hk : IsCompact (F '' A ∪ G '' B) :=
    ((isCompact_Icc.prod isCompact_Icc).image hF).union
      ((isCompact_Icc.prod isCompact_Icc).image hG)
  have hc : Ω ⊆ F '' A ∪ G '' B := by
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hf.surjOn hw
    rcases inside_rectangles a b k hab with hm | ⟨z,hz,hp,hz'⟩
    · exact Or.inl ⟨(a,b),hm,rfl⟩
    right
    exact ⟨z,hz,(he z hp.le (fun h => hp.ne' (by simp [h]))).trans (congrArg F hz')⟩
  rcases closure_minimal hc hk.isClosed hx.1 with ⟨⟨a,b⟩,hab,e⟩ | ⟨⟨a,b⟩,hab,e⟩
  · rcases (show 0 ≤ b from hab.2.1).eq_or_lt with rfl | hb
    · exact Or.inl ⟨a,e⟩
    exact (hx' (e ▸ hf.mapsTo hb)).elim
  rcases (show 0 ≤ b from hab.2.1).eq_or_lt with rfl | hb
  · by_cases h : a = 0
    · exact Or.inr (by simpa [h] using e)
    rw [he _ le_rfl (fun eq => h (congrArg Prod.fst eq))] at e
    left
    exact ⟨k+a/a^2, by simpa [invertAt,inversion,affine] using e⟩
  exact (hx' (e ▸ hg.mapsTo hb)).elim

lemma band {y : ℝ} (hy : y ∈ gates) : y ∈ Icc (1:ℝ) 4 := by
  rcases hy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem order_between (hm : StrictMonoOn s (Icc 1 4)) {a : ℝ}
    (ha : a ∈ Icc (s 2) (s 3)) : Ordered s a := by
  constructor
  · exact fun y hy => (hm (band (Or.inl hy)) (by norm_num) hy.2).trans_le ha.1
  · exact fun y hy => ha.2.trans_lt (hm (by norm_num) (band (Or.inr hy)) hy.1)

theorem reciprocal_order (ho : Ordered s k) : Ordered (reciprocal s k) 0 := by
  exact ⟨fun _ hy => one_div_neg.mpr (sub_neg.mpr (ho.1 _ hy)),
    fun _ hy => one_div_pos.mpr (sub_pos.mpr (ho.2 _ hy))⟩

theorem order_outside (hm : StrictMonoOn s (Icc 1 4)) (hk : k ∈ Ioo (s 2) (s 3))
    {a : ℝ} (ha : a ≤ s 1 ∨ s 4 ≤ a) :
    a ≠ k ∧ Ordered (reciprocal s k) (1/(a-k)) := by
  have h := order_between hm (Ioo_subset_Icc_self hk)
  have h' := reciprocal_order h
  rcases ha with ha|ha
  · have h₁ : s 1 < k := (hm (by norm_num) (by norm_num) (by norm_num : (1:ℝ) < 2)).trans hk.1
    have h₂ := ha.trans_lt h₁
    refine ⟨h₂.ne,?_,fun y hy => (one_div_neg.mpr (sub_neg.mpr h₂)).trans (h'.2 y hy)⟩
    intro y hy
    exact one_div_lt_one_div_of_neg_of_lt (sub_neg.mpr (h.1 y hy))
      (sub_lt_sub_right (ha.trans_lt (hm (by norm_num) (band (Or.inl hy)) hy.1)) k)
  have h₁ : k < s 4 := hk.2.trans (hm (by norm_num) (by norm_num) (by norm_num : (3:ℝ) < 4))
  have h₂ := h₁.trans_le ha
  refine ⟨h₂.ne',fun y hy => (h'.1 y hy).trans (one_div_pos.mpr (sub_pos.mpr h₂)),?_⟩
  intro y hy
  exact one_div_lt_one_div_of_lt (sub_pos.mpr (h.2 y hy))
    (sub_lt_sub_right ((hm (band (Or.inr hy)) (by norm_num) hy.2).trans_le ha) k)

end LocalizedBoundary.HalfPlane
