module
public import SingleControl.ConeHeatRead
public import SingleControl.JointWallRealization

/-! # Restriction of supported amplitudes and L² families to the active interval -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Cone.Rough
open SingleControl.Reset (Drive Gap)
set_option maxHeartbeats 750000
variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {φ α : ℝ → ℝ} {h : Domain Ω Γ} {Y : H Ω} {T a d η ε b : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L] {A : L → ℝ → ℝ}
  {I J : Set ℝ}


theorem shift_map (E : Type) [NormedAddCommGroup E] (ha : 0 ≤ a) (he : a+d ≤ T) :
    ∃ S : C(Lp E 2 (time T),Lp E 2 (time d)),
      ∀ z, ⇑(S z) =ᵐ[time d] fun t => z (a+t) := by
  choose S hs using fun z : Lp E 2 (time T) => shift_Lp ha he z
  refine ⟨⟨S,?_⟩,hs⟩
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp (z-w)).ne
  have hm := Measure.restrict_mono_set (volume : Measure ℝ) (Icc_subset_Icc ha he)
  have hh : ⇑(S z - S w : Lp E 2 (time d)) =ᵐ[time d]
      ⇑(z - w : Lp E 2 (time T)) ∘ (fun t => a+t) := by
    filter_upwards [Lp.coeFn_sub (S z) (S w),hs z,hs w,shift_ae ha he (Lp.coeFn_sub z w)]
      with t ht hz hw he'
    rw [Function.comp_apply,ht,Pi.sub_apply,hz,hw,he',Pi.sub_apply]
  rw [eLpNorm_congr_ae hh,eLpNorm_comp_measurePreserving
    ((Lp.memLp (z-w)).mono_measure hm).aestronglyMeasurable (shift_preserves a d)]
  exact eLpNorm_mono_measure _ hm

theorem compact_window (hT : 0 < T) (hc : IsCompact J) (hi : J ⊆ Ioo 0 T) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < T ∧ J ⊆ Ioo x y := by
  rcases J.eq_empty_or_nonempty with hj|hj
  · obtain ⟨x,hx,hx'⟩ := exists_between hT
    obtain ⟨y,hy,hy'⟩ := exists_between hx'
    exact ⟨x,y,hx,hy,hy',by simp [hj]⟩
  obtain ⟨s,hs,hs'⟩ := hc.exists_isMinOn hj continuous_id.continuousOn
  obtain ⟨t,ht,ht'⟩ := hc.exists_isMaxOn hj continuous_id.continuousOn
  obtain ⟨x,hx,hx'⟩ := exists_between (hi hs).1
  obtain ⟨y,hy,hy'⟩ := exists_between (hi ht).2
  exact ⟨x,y,hx,(hx'.trans_le (hs' ht)).trans hy,hy',
    fun z hz => ⟨hx'.trans_le (hs' hz),(ht' hz).trans_lt hy⟩⟩

theorem delay_background (ha : 0 ≤ a) (hA : Background d d I A) :
    Background (a+d) (a+d) ((fun t => a+t) '' I) (fun k => JointWall.delay a (A k)) := by
  have hi := hA.inner
  rw [sub_self] at hi
  refine JointWall.background (fun k => (hA.valid k).smooth.comp (contDiff_id.sub contDiff_const))
    (hA.compact.image (continuous_const.add continuous_id)) ?_
    (fun k => JointWall.delayed_support (hA.common k) a) ?_
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨add_pos_of_nonneg_of_pos ha (hi ht).1,add_lt_add_right (hi ht).2 _⟩
  intro n
  apply ((hA.joint n).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).congr
  rintro ⟨k,t⟩
  exact (congrFun (iteratedDeriv_comp_sub_const n (A k) a) t).symm


def advance (a : ℝ) (α : ℝ → ℝ) (t : ℝ) := α (a+t)

theorem advance_background (hA : Background (a+d) (a+d) I A)
    (hi : I ⊆ Ioo a (a+d)) :
    Background d d ((fun t => -a+t) '' I) (fun k => advance a (A k)) := by
  have he : (fun k => advance a (A k)) = fun k => JointWall.delay (-a) (A k) := by
    funext k t
    simp only [advance,JointWall.delay,sub_neg_eq_add,add_comm]
  rw [he]
  refine JointWall.background (fun k => (hA.valid k).smooth.comp (contDiff_id.sub contDiff_const))
    (hA.compact.image (continuous_const.add continuous_id)) ?_
    (fun k => JointWall.delayed_support (hA.common k) (-a)) ?_
  · rintro _ ⟨t,ht,rfl⟩
    constructor <;> linarith [(hi ht).1,(hi ht).2]
  intro n
  apply ((hA.joint n).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).congr
  rintro ⟨k,t⟩
  exact (congrFun (iteratedDeriv_comp_sub_const n (A k) (-a)) t).symm

theorem delay_primitive (ha : 0 ≤ a) (hA : Background d d I A) (k : L) (t : ℝ) :
    primitive (JointWall.delay a (A k)) t = primitive (A k) (t-a) := by
  have hi := hA.inner
  rw [sub_self] at hi
  have hz : (∫ s in (0:ℝ)..(0-a), A k s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge (sub_le_self _ ha)]
    exact fun s hs => Function.notMem_support.mp fun hn =>
      (hi (hA.common k (subset_tsupport _ hn))).1.not_ge hs.2
  have hc := (hA.valid k).smooth.continuous
  unfold primitive JointWall.delay
  rw [intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable 0 _),intervalIntegral.integral_symm 0 (0-a),hz,neg_zero,zero_add]

end SingleControl.Cone.Passive
