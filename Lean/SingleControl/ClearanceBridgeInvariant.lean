module
public import SingleControl.ClearanceBridgeFixed
public import SingleControl.SignedCleared

/-! # Independence of the outward extension in the cut comparison -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

variable {n : Cut.OutwardLift p Y} {x : Plane}
open Metric

theorem same_field (dom : Domain Ω Γ) (m n : Cut.OutwardLift p Y) :
    EqOn m.Z n.Z (closure Ω) := by
  have he : m.Z =ᵐ[volume.restrict Ω] n.Z := by
    filter_upwards [m.signed,n.signed] with x hm hn
    exact vectorEquiv.injective (neg_injective (hm.symm.trans hn))
  have hi := Measure.eqOn_of_ae_eq he m.smooth.continuous.continuousOn
    n.smooth.continuous.continuousOn
    (by rw [dom.isOpen.interior_eq]; exact subset_closure)
  exact hi.closure m.smooth.continuous n.smooth.continuous

theorem curves {Z : Plane → Plane} {f g : ℝ → Plane} (hs : ContDiff ℝ ∞ Z)
    (hf : ∀ t ∈ Icc 0 L, HasDerivAt f (Z (f t)) t)
    (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (Z (g t)) t)
    (hi : f 0 = g 0) : EqOn f g (Icc 0 L) := by
  have hu := HasDerivAt.continuousOn hf
  have hv := HasDerivAt.continuousOn hg
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨M,hM⟩ := hs.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Plane) (max A B)) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => Z)
    (s := fun _ => closedBall 0 (max A B)) (fun _ _ => hM) hu
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ hv
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ hi
  · exact fun t ht => mem_closedBall_zero_iff.mpr
      ((hA t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
  · exact fun t ht => mem_closedBall_zero_iff.mpr
      ((hB t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))

theorem same_path (dom : Domain Ω Γ) (n : Cut.OutwardLift p Y)
    (h : x ∈ Cut.initial m.flow (closure Ω) L) (ht : t ∈ Icc 0 L) :
    m.flow.Φ t x = n.flow.Φ t x := by
  have hf (t : ℝ) (ht : t ∈ Icc 0 L) :
      HasDerivAt (fun r => m.flow.Φ r x) (n.Z (m.flow.Φ t x)) t := by
    rw [← same_field dom m n (h t ht)]
    exact m.flow.curve x t
  exact curves n.smooth hf (fun t _ => n.flow.curve x t)
    ((m.flow.identity x).trans (n.flow.identity x).symm) ht

theorem retained (dom : Domain Ω Γ) (m n : Cut.OutwardLift p Y) (L : ℝ)
    {D : Set Plane} (hi : D ⊆ closure Ω) :
    Cut.initial m.flow D L ⊆ Cut.initial n.flow D L := by
  intro x hx t ht
  have h : x ∈ Cut.initial m.flow (closure Ω) L := fun s hs => hi (hx s hs)
  rw [← same_path dom n h ht]
  exact hx t ht

theorem back (dom : Domain Ω Γ) (n : Cut.OutwardLift p Y) (hL : 0 ≤ L)
    (hx : x ∈ Cut.finalSet m.flow Ω L) :
    m.flow.Φ (-L) x = n.flow.Φ (-L) x ∧ x ∈ Cut.finalSet n.flow Ω L := by
  have h := same_path dom n (Cut.accepted m.flow hL hx).1 (right_mem_Icc.mpr hL)
  rw [← m.flow.add,add_neg_cancel,m.flow.identity] at h
  refine ⟨?_,?_⟩
  · conv_rhs => rw [h,← n.flow.add,neg_add_cancel,n.flow.identity]
  rw [← Cut.image]
  exact ⟨_,retained dom m n L subset_closure (Cut.backward m.flow hx),h.symm⟩

theorem agreement (dom : Domain Ω Γ) (m n : Cut.OutwardLift p Y) (hL : 0 ≤ L)
    (u : Scalar Ω) :
    (Cut.last m.flow dom.isOpen L hL).operator dom.isOpen u =
    (Cut.last n.flow dom.isOpen L hL).operator dom.isOpen u := by
  apply Lp.ext
  refine ((Cut.last m.flow dom.isOpen L hL).act_ae dom.isOpen u).trans
    (EventuallyEq.trans ?_ ((Cut.last n.flow dom.isOpen L hL).act_ae dom.isOpen u).symm)
  refine Eventually.of_forall fun x => ?_
  change (Cut.finalSet m.flow Ω L).indicator (⇑u ∘ m.flow.Φ (-L)) x =
    (Cut.finalSet n.flow Ω L).indicator (⇑u ∘ n.flow.Φ (-L)) x
  by_cases hx : x ∈ Cut.finalSet m.flow Ω L
  · obtain ⟨he,hy⟩ := back dom n hL hx
    rw [indicator_of_mem hx,indicator_of_mem hy,Function.comp_apply,Function.comp_apply,he]
  have hy : x ∉ Cut.finalSet n.flow Ω L := fun h => hx (back dom m hL h).2
  rw [indicator_of_notMem hx,indicator_of_notMem hy]

theorem realization (dom : Domain Ω Γ) (hY : ProfileLift p Y) (m : Cut.OutwardLift p Y) :
    Cut.realizes m dom := by
  obtain ⟨n,hn⟩ := Cut.effective_cut dom hY
  intro ν L b hν hL hb Q hc P hp ε he
  filter_upwards [hn ν L b hν hL hb Q hc P hp ε he] with δ hδ
  refine ⟨hδ.1,hδ.2.1,?_⟩
  intro f hf x
  obtain ⟨z,hz,hc'⟩ := hδ.2.2 f hf x
  refine ⟨z,hz,?_⟩
  intro q hq hu
  rw [agreement dom m n hL.le]
  exact hc' q hq hu

end SingleControl.ClearanceBridge
