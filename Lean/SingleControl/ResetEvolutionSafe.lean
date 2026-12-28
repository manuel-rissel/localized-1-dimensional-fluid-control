module
public import SingleControl.ResetEvolutionTiming

/-! # Uniform estimates with a shortened free interval -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}


variable {D : Set (Data Ω b)} {ε : ℝ}

abbrev Variation (Ω : Set Plane) := Scalar Ω × Solenoidal Ω × ℝ

/-- Perturb the input to J, allow an energy error at its output and
charge the operation time against the next free interval. -/
def Safe (ν δ : ℝ) (L : Drive Ω b → ℝ → H Ω) (Z W : C(Data Ω b, Scalar Ω))
    (J : Update Ω) (ε : ℝ) (r : Data Ω b × Variation Ω) : Prop :=
  let s := min (δ/2) |r.2.2.2|
  ∀ q, Gap ν (δ-s) (fun t => L r.1.2 (s+t)) (J (Z r.1 + r.2.1) + r.2.2.1) q →
    ‖q-W r.1‖ < ε

theorem safe_near (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ) (hε : 0 < ε)
    {L : Drive Ω b → ℝ → H Ω} {Z W : C(Data Ω b, Scalar Ω)} {J : Update Ω}
    (hL : ∀ f, MemLp (L f) 2 (volume.restrict (Icc 0 δ)))
    (hC : ∀ f g, cost (L f - L g) 0 δ ≤ ‖f-g‖^2)
    (p : Data Ω b) (hp : Gap ν δ (L p.2) (J (Z p)) (W p)) :
    (p,0) ∈ interior {r | Safe ν δ L Z W J ε r} := by
  obtain ⟨u,v,hv,hw⟩ := hp
  obtain ⟨C,hpos,h⟩ := late_strong dom hν hd u (hL p.2) hv
  let t (r : Data Ω b × Variation Ω) := min (δ/2) |r.2.2.2|
  have ht : Continuous t := continuous_const.min continuous_snd.snd.snd.abs
  have ht' (r) : t r ∈ Icc 0 (δ/2) := ⟨le_min (half_pos hd).le (abs_nonneg _),min_le_left _ _⟩
  have hc : Continuous (fun r => u.U (t r)) := u.continuous.comp_continuous ht
    (fun r => ⟨(ht' r).1,(ht' r).2.trans (half_lt_self hd).le⟩)
  let x (r : Data Ω b × Variation Ω) := J (Z r.1+r.2.1) + r.2.2.1
  have hx : Continuous x :=
    (J.continuous.comp ((Z.continuous.comp continuous_fst).add continuous_snd.fst)).add
      continuous_snd.snd.fst
  let H (r : Data Ω b × Variation Ω) :=
    Real.sqrt (C * (‖(x r).val-u.U (t r)‖^2 + ‖r.1.2-p.2‖^2)) + ‖W p-W r.1‖
  have hH : Continuous H :=
    (continuous_const.mul (((hx.subtype_val.sub hc).norm.pow 2).add
      ((continuous_fst.snd.sub continuous_const).norm.pow 2))).sqrt.add
      (continuous_const.sub (W.continuous.comp continuous_fst)).norm
  have hz : H (p,0) = 0 := by simp [H,x,t,min_eq_right (half_pos hd).le,u.initial]
  rw [mem_interior_iff_mem_nhds]
  have hh : H (p,0) < ε := hz.trans_lt hε
  filter_upwards [(hH.tendsto (p,0)).eventually (gt_mem_nhds hh)] with r hr
  intro q hq
  have hu := h (ht' r) (hL r.1.2) hq
  rw [hw] at hu
  have he : ‖q-W p‖ ≤ Real.sqrt (C * (‖(x r).val-u.U (t r)‖^2 + ‖r.1.2-p.2‖^2)) :=
    Real.le_sqrt_of_sq_le (hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (hC _ _)) hpos))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W p) _).trans_lt
    ((add_le_add he le_rfl).trans_lt hr)

theorem safe_uniform (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ) (hε : 0 < ε)
    {L : Drive Ω b → ℝ → H Ω} {Z W : C(Data Ω b, Scalar Ω)} {J : Update Ω}
    (hL : ∀ f, MemLp (L f) 2 (volume.restrict (Icc 0 δ)))
    (hC : ∀ f g, cost (L f - L g) 0 δ ≤ ‖f-g‖^2)
    (hc : IsCompact D) (h : ∀ p : Data Ω b, Gap ν δ (L p.2) (J (Z p)) (W p)) :
    ∃ η ∈ Ioo 0 δ, ∀ p ∈ D, ∀ r : Scalar Ω, ‖r-Z p‖ < η →
      ∀ x : Solenoidal Ω, ‖x-J r‖ < η → ∀ s ∈ Ico 0 η,
      ∀ q, Gap ν (δ-s) (fun t => L p.2 (s+t)) x q → ‖q-W p‖ < ε := by
  let U := interior {r | Safe ν δ L Z W J ε r}
  have hs : D ×ˢ ({0} : Set (Variation Ω)) ⊆ U := by
    rintro ⟨p,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact safe_near dom hν hd hε hL hC p (h p)
  obtain ⟨V,W',_,hw,hV,hW,hU⟩ := generalized_tube_lemma hc isCompact_singleton isOpen_interior hs
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨min ρ (δ/2),⟨lt_min hρ (half_pos hd),(min_le_right _ _).trans_lt (half_lt_self hd)⟩,?_⟩
  intro p hp r hr x hx s hs q hq
  let v : Variation Ω := (r-Z p,x-J r,s)
  have hv : v ∈ W' := by
    apply hρ'
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact max_lt (lt_min_iff.mp hr).1 (max_lt (lt_min_iff.mp hx).1 (lt_min_iff.mp hs.2).1)
  have hi := interior_subset (hU (show (p,v) ∈ V ×ˢ W' from ⟨hV hp,hv⟩))
  change Safe ν δ L Z W J ε (p,v) at hi
  simp only [Safe,v,abs_of_nonneg hs.1,min_eq_right (lt_min_iff.mp hs.2).2.le,add_sub_cancel] at hi
  exact hi _ hq

end SingleControl.Reset
