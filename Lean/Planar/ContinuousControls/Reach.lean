module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.FiniteControls.Family
public import Planar.Approximation.Interval

/-! # Reachability with smoothly time-dependent coefficient families

We keep the controls witnessing a whole compact family of endpoints.
At a concatenation the two time windows are fixed across parameters.
Their coefficients are extended by zero and added on the translated clocks.
-/

@[expose] public noncomputable section
namespace Planar.ContinuousControls
open Set ControlFoundations ControlFoundations.Registry ControlFoundations.WeakGluing
open ControlFoundations.ForcedEvolution (phase)
open ControlFoundations.ForcedReach (FreeEndpoint)
open ControlFoundations.PhysicalObservations (realization strong)
open Planar.FiniteControls (Signals total translate append_force append_admissible)
open scoped ContDiff
attribute [local irreducible] FlowAnalysis.TorusSobolev.HasOrder
variable {ι : Type} [Fintype ι] {K : Type*} [TopologicalSpace K]
  {G : ι → C(Torus,Plane)} {ν T a b d : ℝ} {f : ℝ → L2} {x y z : K → L2} {m : ℕ}
set_option maxHeartbeats 1300000

/-- One compact subset of the open pulse interval works for all
parameters and all components, as in the availability condition. -/
def CommonSupport {ι K : Type*} (S : ℝ) (c : K → ι → ℝ → ℝ) : Prop :=
  ∃ B : Set ℝ, IsCompact B ∧ B ⊆ Ioo 0 S ∧ ∀ p i, tsupport (c p i) ⊆ B

theorem CommonSupport.zero {ι K : Type*} (S : ℝ) :
    CommonSupport S (fun _ : K => (0 : ι → ℝ → ℝ)) :=
  ⟨∅,isCompact_empty,empty_subset _,by simp⟩

theorem CommonSupport.append {ι : Type} {K : Type*} {c e : K → ι → ℝ → ℝ}
    (hc : CommonSupport (b-a) c) (he : CommonSupport (d-b) e)
    (hab : a ≤ b) (hbd : b ≤ d) :
    CommonSupport (d-a) (fun p => c p + translate (b-a) (e p)) := by
  obtain ⟨A,hA,ha,hs⟩ := hc
  obtain ⟨B,hB,hb,ht⟩ := he
  refine ⟨A ∪ ((fun t => t+(b-a)) '' B),hA.union (hB.image (continuous_id.add continuous_const)),
    union_subset ?_ ?_,?_⟩
  · intro t h
    exact ⟨(ha h).1,by linarith [(ha h).2]⟩
  · rintro _ ⟨t,h,rfl⟩
    exact ⟨by linarith [(hb h).1],by linarith [(hb h).2]⟩
  · intro p i
    exact (tsupport_add _ _).trans (union_subset_union (hs p i) (fun t h =>
      ⟨t-(b-a),ht p i (tsupport_comp_subset_preimage _ (continuous_id.sub continuous_const) h),
        sub_add_cancel _ _⟩))

def Reach (G : ι → C(Torus,Plane)) (ν : ℝ) (f : ℝ → L2) (a b : ℝ) (x y : K → L2) : Prop :=
  a ≤ b ∧ ∃ c : K → ι → ℝ → ℝ, (∀ p, Signals (b-a) (c p)) ∧
    CommonSupport (b-a) c ∧
    (∀ i n, Continuous (fun z : K × ℝ => iteratedDeriv n (c z.1 i) z.2)) ∧
    ∀ p, ∃ u, Solution ν (b-a) (x p) (total (fun t => f (a+t)) G (c p)) u ∧ u (b-a) = y p

theorem Reach.same (h : Reach G ν f a a x y) : x = y := by
  obtain ⟨_,c,_,_,_,hu⟩ := h
  funext p
  obtain ⟨u,hs,he⟩ := hu p
  rw [sub_self] at he
  exact hs.initial.symm.trans he

theorem Reach.append (h : Reach G ν f a b x y) (h' : Reach G ν f b d y z) :
    Reach G ν f a d x z := by
  rcases h.1.eq_or_lt with rfl | hab
  · rwa [h.same]
  rcases h'.1.eq_or_lt with rfl | hbd
  · rwa [← h'.same]
  obtain ⟨_,c,hc,hsc,hj,hu⟩ := h
  obtain ⟨_,e,he,hse,hk,hv⟩ := h'
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr hbd
  refine ⟨(hab.trans hbd).le,fun p => c p + translate (b-a) (e p),?_,hsc.append hse hab.le hbd.le,?_,?_⟩
  · intro p
    rw [show d-a = b-a+(d-b) by ring]
    exact append_admissible h₁.le h₂.le (hc p) (he p)
  · intro i n
    have hr := (hk i n).comp (continuous_fst.prodMk
      (continuous_snd.sub (continuous_const (y := b-a))) :
        Continuous (fun w : K × ℝ => (w.1,w.2-(b-a))))
    apply ((hj i n).add hr).congr
    rintro ⟨p,t⟩
    have h₃ : ContDiff ℝ n (c p i) := (hc p i).1.of_le (by simp)
    have h₄ : ContDiff ℝ n (fun t => e p i (t-(b-a))) :=
      ((he p i).1.comp (contDiff_id.sub contDiff_const)).of_le (by simp)
    change _ = iteratedDeriv n (c p i + fun t => e p i (t-(b-a))) t
    rw [iteratedDeriv_add h₃.contDiffAt h₄.contDiffAt,iteratedDeriv_comp_sub_const]
    rfl
  · intro p
    obtain ⟨u,hU,hU'⟩ := hu p
    obtain ⟨v,hV,hV'⟩ := hv p
    rw [← hU'] at hV
    have hw := join_solution h₁ h₂ hU hV
    rw [append_force G f (hc p) (he p)] at hw
    rw [show d-a = b-a+(d-b) by ring]
    exact ⟨_,hw,(join_terminal _ _ h₂ u v).trans hV'⟩

theorem Reach.free (hab : a ≤ b)
    (hs : ∀ p, ∃ u, Solution ν (b-a) (x p) (fun t => f (a+t)) u ∧ u (b-a) = y p) :
    Reach G ν f a b x y := by
  refine ⟨hab,fun _ => 0,fun _ _ => ⟨contDiff_const,HasCompactSupport.zero,by simp⟩,
    CommonSupport.zero _,?_,?_⟩
  · intro i n
    have hz : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_const
    exact (hz.continuous_iteratedDeriv n (by simp)).comp continuous_snd
  · have h : total (fun t => f (a+t)) G 0 = (fun t => f (a+t)) := by
      funext t
      simp [total]
    simp only [h]
    exact hs

def evolution (K : Type*) [TopologicalSpace K] (G : ι → C(Torus,Plane))
    (m : ℕ) (ν T : ℝ) (f : ℝ → L2) (he : FreeEndpoint m ν T f) :
    ControlFoundations.Families.Evolution C(K,phase m) where
  terminalTime := T
  reaches a b U V := Reach G ν f a b (fun p => realization m (U p).val)
    (fun p => realization m (V p).val)
  concatenate := by
    intro a b d U V W h h'
    exact Reach.append h h'
  endpoint := by
    intro a b ha hb hab U
    obtain ⟨F,hF⟩ := he a b ha hb hab
    exact ⟨F.comp U,Reach.free hab.le (fun p => hF (U p))⟩

theorem reaches_free (he : FreeEndpoint m ν T f) (hab : a ≤ b) {U V : C(K,phase m)}
    (hs : ∀ p, ∃ u, Solution ν (b-a) (realization m (U p).val) (fun t => f (a+t)) u ∧
      u (b-a) = realization m (V p).val) :
    (evolution K G m ν T f he).reaches a b U V :=
  Reach.free hab hs

def LastJump (G : ι → C(Torus,Plane)) (m : ℕ) (ν T : ℝ) (f : ℝ → L2)
    (he : FreeEndpoint m ν T f) : Prop :=
  ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K],
  ∀ b : phase m, ∀ V : C(K,strong m),
    (evolution K G m ν T f he).Relates (ContinuousMap.const K b)
      (ContinuousMap.const K b +
        ContinuousLinearMap.compLeftContinuous ℝ K (ForcedSpace.direction m) V)

end Planar.ContinuousControls
