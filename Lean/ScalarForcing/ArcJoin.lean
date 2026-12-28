module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.RoughArc

/-! # Implementing the jumps between rapid Euler arcs -/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing.Insertion

open Set Metric Filter Families ForcedSpace ForcedEvolution
open FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalObservations (strong)
open scoped Topology

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 800000

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ}
    {e : Evolution C(K,phase m)} {A B C' D W : SmoothField}
    {v w u z : K → SmoothField} {h k ε η ρ : ℝ}

/-- A pulse along a field, with arbitrary continuous amplitude. -/
def Act (e : Evolution C(K,phase m)) (W : SmoothField) : Prop :=
  ∀ (x : C(K,phase m)) (μ : C(K,ℝ)), ∃ y, e.Relates x y ∧
    ∀ p, (y p).val = (x p).val + μ p • realize m W

theorem act_of_mem (hid : ∀ x, e.Relates x x) (hA : A ∈ solenoidalFields)
    (ha : realize m A ∈ ambient e hid) : Act e A := by
  let d : strong m := ⟨realize m A,realize_mem_smoothStates m A hA,momentum_zero ha⟩
  exact fun x μ => ⟨_,(mem_ambient_iff e hid d).mp ha x μ,fun _ => rfl⟩

theorem Act.zero (hid : ∀ x, e.Relates x x) : Act e 0 := by
  intro x μ
  exact ⟨x,hid x,by intro p; rw [map_zero,smul_zero,add_zero]⟩

theorem Act.neg (hA : Act e A) : Act e (-A) := by
  intro x μ
  obtain ⟨y,hy,h⟩ := hA x (-μ)
  exact ⟨y,hy,by intro p; rw [h,ContinuousMap.neg_apply,neg_smul,map_neg,smul_neg]⟩

theorem Act.sub (hA : Act e A) (hB : Act e B) : Act e (A-B) := by
  intro x μ
  obtain ⟨y,hy,h⟩ := hA x μ
  obtain ⟨z,hz,h'⟩ := hB.neg y μ
  exact ⟨z,e.trans hy hz,fun p => by rw [h',h,sub_eq_add_neg,map_add,smul_add,add_assoc]⟩

/-- The unbounded part of the intermediate shift is the *difference*
of the next and previous Euler backgrounds. In particular this part
vanishes at an insertion on a continuous arc. -/
theorem Step.join (left : Step e h A B v w η (ρ/4))
    (right : Step e k C' D u z ρ ε) (hh : 0 < h) (hk : 0 < k) (hr : 0 < ρ)
    (hchange : Act e (C'-B)) (hpulse : Act e W) (μ : C(K,ℝ))
    (hclose : ∀ p, dist (realize m (w p) + μ p • realize m W) (realize m (u p)) < ρ/4) :
    Step e (h+k) A D v z η ε := by
  filter_upwards [eventually_mem_nhdsWithin,left,right] with δ hδ hl hr'
  change 0 < δ at hδ
  intro a ha ht x hx
  rw [mul_add,← add_assoc] at ht
  have hb : a+δ*h ≤ e.terminalTime := (le_add_of_nonneg_right
    (mul_nonneg hδ.le hk.le)).trans ht
  obtain ⟨_,y,hy,hpend,hnear⟩ := hl a ha hb x hx
  obtain ⟨y',hy',hshift⟩ := hchange y (ContinuousMap.const K δ⁻¹)
  obtain ⟨y'',hy'',hshift'⟩ := hpulse y' μ
  obtain ⟨x',hreach,hx'⟩ := PairedMesh.implement ha hb hy (e.trans hpend (e.trans hy' hy''))
    (isOpen_ball (x := y'') (ε := ρ/2)) (mem_ball_self (half_pos hr))
  have hnear' : Near x' C' u δ ρ := by
    intro p
    have hp : dist (x' p).val (y'' p).val < ρ/2 :=
      (ContinuousMap.dist_lt_iff (half_pos hr)).mp hx' p
    have heq : δ⁻¹ • realize m B + realize m (w p) +
        (δ⁻¹ • realize m (C'-B)) + μ p • realize m W =
        δ⁻¹ • realize m C' + (realize m (w p) + μ p • realize m W) := by
      rw [map_sub,smul_sub]; abel
    have he : dist (y'' p).val
        (δ⁻¹ • realize m C' + (realize m (w p) + μ p • realize m W)) < ρ/4 := by
      rw [hshift',hshift,ContinuousMap.const_apply,← heq,dist_add_right,dist_add_right]
      exact hnear p
    refine (dist_triangle _ _ _).trans_lt ((add_lt_add hp ?_).trans_eq (add_halves _))
    refine (dist_triangle _ _ _).trans_lt ((add_lt_add he ?_).trans_eq (show ρ/4 + ρ/4 = ρ/2 by ring))
    · rw [dist_add_left]
      exact hclose p
  obtain ⟨t,z',ht',hz',htnear⟩ := hr' (a+δ*h) (by positivity) ht x' hnear'
  refine ⟨t,z',?_,hz',htnear⟩
  rw [mul_add,← add_assoc]
  intro r hr₀
  obtain ⟨b,hb',hb'',t',hfree,hb'''⟩ := ht' r hr₀
  exact ⟨b,⟨(lt_add_of_pos_right a (mul_pos hδ hh)).trans hb'.1,hb'.2⟩,hb'',t',
    e.concatenate hreach hfree,hb'''⟩

/-- Endpoint shifts are realized after fixing the physical duration.
The idle interval absorbs all the unused time. -/
theorem relates (hid : ∀ x, e.Relates x x) (hh : 0 < h)
    (hA : Act e A) (hB : Act e B) (U Z : C(K,phase m))
    (hword : ∀ ε > 0, ∃ η > 0, ∃ v w : K → SmoothField,
      (∀ p, dist (U p).val (realize m (v p)) < η/2) ∧
      (∀ p, dist (realize m (w p)) (Z p).val < ε) ∧
      Step e h A B v w η ε) :
    e.Relates U Z := by
  intro ε hε
  obtain ⟨r,hr,hfill⟩ := hid Z ε hε
  let s := r
  have hs : 0<s := hr
  obtain ⟨η,hη,v,w,hv,hw,hwordstep⟩ := hword (s/2) (half_pos hs)
  obtain ⟨b₀,hb₀,hstep⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hwordstep
  refine ⟨min r (η/4),lt_min hr (by positivity),?_⟩
  intro a b ha hb hab hlen U' hU'
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hb₀ (div_pos (sub_pos.mpr hab) hh))
  have htime := (lt_div_iff₀ hh).mp (hδ'.trans_le (min_le_right _ _))
  obtain ⟨x,hx,hx'⟩ := hA U' (ContinuousMap.const K δ⁻¹)
  obtain ⟨d,hd,hjump⟩ := hx (η/4) (by positivity)
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min hd (sub_pos.mpr htime))
  rw [lt_min_iff] at hl'
  have hend : a+l+δ*h < b := by linarith
  have has : 0 ≤ a+l := by positivity
  obtain ⟨x',hreach,hdist⟩ := hjump a (a+l) ha
    ((le_add_of_nonneg_right (mul_nonneg hδ.le hh.le)).trans (hend.le.trans hb))
    (by linarith) (by linarith) U' (by simpa using hd)
  have hnear : Near x' A v δ η := by
    intro p
    have h₁ : dist (x' p).val (x p).val < η/4 :=
      (ContinuousMap.dist_lt_iff (by positivity : 0 < η/4)).mp hdist p
    have h₂ : dist (U' p).val (U p).val < η/4 :=
      (ContinuousMap.dist_lt_iff (by positivity : 0 < η/4)).mp
        (hU'.trans_le (min_le_right _ _)) p
    have h₃ := dist_triangle (U' p).val (U p).val (realize m (v p))
    refine (dist_triangle _ (x p).val _).trans_lt ((add_lt_add h₁ ?_).trans_eq
      (show η/4 + (η/4+η/2) = η by ring))
    rw [hx',ContinuousMap.const_apply,add_comm (U' p).val,dist_add_left]
    exact h₃.trans_lt (add_lt_add h₂ (hv p))
  obtain ⟨_,y,hy,hpend,hclose⟩ := hstep
    (show δ ∈ Ioo 0 b₀ from ⟨hδ,hδ'.trans_le (min_le_left _ _)⟩)
    (a+l) has (hend.le.trans hb) x' hnear
  obtain ⟨y',hy',hyval⟩ := hB y (ContinuousMap.const K (-δ⁻¹))
  have ht : dist y' Z < s := by
    apply (ContinuousMap.dist_lt_iff hs).mpr
    intro p
    rw [Subtype.dist_eq,hyval,ContinuousMap.const_apply]
    refine (dist_triangle _ (realize m (w p)) _).trans_lt
      ((add_lt_add ?_ (hw p)).trans_eq (add_halves _))
    rw [neg_smul,← sub_eq_add_neg,dist_comm,dist_sub_eq_dist_add_right,add_comm,dist_comm]
    exact hclose p
  obtain ⟨z,hz,hz'⟩ := PairedMesh.implement has (hend.le.trans hb) hy (e.trans hpend hy')
    (isOpen_ball (x := Z) (ε := s)) ht
  obtain ⟨V,hV,hV'⟩ := hfill (a+l+δ*h) b (by positivity) hb hend
    (by have := hlen.trans_le (min_le_left _ _); linarith [mul_pos hδ hh]) z hz'
  exact ⟨V,e.concatenate (e.concatenate hreach hz) hV,hV'⟩

end ControlFoundations.ScalarForcing.Insertion
