module
public import SingleControl.ConeFrameNormal

/-! # Periodic arclength frame of a smooth connected wall -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Rough
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
set_option maxHeartbeats 600000


variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {w : WallMotion dom} {L : ℝ} {f : Frame L}

/-- A full arclength parametrization with its outward normal. -/
structure WallOrbit (w : WallMotion dom) (f : Frame L) : Prop where
  runs : ∃ x, f.point = w.path x
  normal : ∀ s, vector (f.n s) = gradient w.ψ (f.point s)
  wall : frontier Ω = range f.point
  inj : InjOn f.point (Ico 0 L)

private lemma minimum_period (w : WallMotion dom) (hc : IsPreconnected (frontier Ω))
    {x : Plane} (hx : x ∈ frontier Ω) :
    ∃ L : ℝ, 0 < L ∧ Function.Periodic (w.path x) L ∧ InjOn (w.path x) (Ico 0 L) := by
  obtain ⟨k,hk,_,_,ht⟩ := w.coordinate hx
  obtain ⟨a,b,hab,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨r,hr,he⟩ := w.reaches_after hc hx hx b
  let A := Icc b r ∩ {t | w.path x t = x}
  have ha : IsCompact A := isCompact_Icc.inter_right
    (isClosed_eq (w.path_smooth _).continuous continuous_const)
  obtain ⟨L,hL,hm⟩ := ha.exists_isMinOn ⟨r,⟨hr.le,le_rfl⟩,he⟩ continuousOn_id
  have hpos := hab.2.trans_le hL.1.1
  have hperiod : Function.Periodic (w.path x) L := by
    intro s
    rw [w.path_add x s L,show w.path x L = x from hL.2]
  have hmin (t : ℝ) (ht : t ∈ Ioo 0 L) (he : w.path x t = x) : False := by
    rcases lt_or_ge t b with hb|hb
    · have hk' : k (w.path x t) = t := hh ⟨hab.1.trans ht.1,hb⟩
      rw [he,hk] at hk'
      exact ht.1.ne hk'
    · exact ht.2.not_ge (hm (show t ∈ A from ⟨⟨hb,ht.2.le.trans hL.1.2⟩,he⟩))
  have hlt {s t : ℝ} (hs : s ∈ Ico 0 L) (ht : t ∈ Ico 0 L) (hst : s < t)
      (he : w.path x s = w.path x t) : False := by
    apply hmin (t-s) ⟨sub_pos.mpr hst,(sub_le_self t hs.1).trans_lt ht.2⟩
    rw [sub_eq_neg_add,w.path_add,← he,← w.path_add,neg_add_cancel,w.path_zero]
  exact ⟨L,hpos,hperiod,fun _ hs _ ht he =>
    le_antisymm (le_of_not_gt fun h => hlt ht hs h he.symm) (le_of_not_gt fun h => hlt hs ht h he)⟩

private lemma curvature {N : ℝ → Plane} (hn : ContDiff ℝ ∞ N)
    (hp : Function.Periodic N L) (hu : ∀ s, (N s).1 ^ 2 + (N s).2 ^ 2 = 1) :
    ∃ k : ℝ → ℝ, Function.Periodic k L ∧ ContDiff ℝ ∞ k ∧
      ∀ s, HasDerivAt N (k s • rotate (N s)) s := by
  have hd (s : ℝ) := (hn.differentiable (by simp) s).hasDerivAt
  have hper : Function.Periodic (deriv N) L := by
    intro s
    have h : HasDerivAt (fun t => N (t+L)) (deriv N (s+L)) s := by
      simpa [Function.comp_def] using (hd (s+L)).scomp s ((hasDerivAt_id' s).add_const L)
    rw [show (fun t => N (t+L)) = N from funext hp] at h
    exact h.unique (hd s)
  have hr := (contDiff_infty_iff_deriv.mp hn).2
  let k := fun s => dot (deriv N s) (rotate (N s))
  refine ⟨k,fun s => by simp only [k,hp s,hper s],
    (hr.fst.mul hn.snd.neg).add (hr.snd.mul hn.fst),?_⟩
  intro s
  have h₁ : HasDerivAt (fun t => (N t).1) (deriv N s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
  have h₂ : HasDerivAt (fun t => (N t).2) (deriv N s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
  have he := ((h₁.pow 2).add (h₂.pow 2)).unique
    ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq (Eventually.of_forall hu))
  norm_num at he
  apply (hd s).congr_deriv
  ext <;> simp [k,dot,rotate]
  · linear_combination -(deriv N s).1 * hu s + (N s).1 / 2 * he
  · linear_combination -(deriv N s).2 * hu s + (N s).2 / 2 * he

/-- The normalized Hamiltonian runs along the entire boundary once
in the positive minimal period. The Frenet equation defines curvature. -/
theorem frame_exists (w : WallMotion dom) : ∃ (L : ℝ) (f : Frame L), WallOrbit w f := by
  obtain ⟨γ,hγ,hwall⟩ := dom.wall_curve
  have hc : IsPreconnected (frontier Ω) := hwall ▸ isPreconnected_range hγ.continuous
  let x := γ 0
  have hx : x ∈ frontier Ω := hwall ▸ mem_range_self (f := γ) (0:ℝ)
  obtain ⟨L,hL,hp,hi⟩ := minimum_period w hc hx
  let N := vectorEquiv.symm ∘ gradient w.ψ ∘ w.path x
  have he (t : ℝ) : vector (N t) = gradient w.ψ (w.path x t) :=
    vectorEquiv.apply_symm_apply _
  have hn : ContDiff ℝ ∞ N :=
    vectorEquiv.symm.contDiff.comp ((smooth_gradient w.smooth).comp (w.path_smooth x))
  have hpn : Function.Periodic N L := by
    intro t
    simp only [N,Function.comp_apply,hp t]
  have hu (s : ℝ) : (N s).1 ^ 2 + (N s).2 ^ 2 = 1 := by
    have hs : ⟪vector (N s),vector (N s)⟫_ℝ = (1:ℝ) := by
      rw [he,real_inner_self_eq_norm_sq,w.normal (w.on_wall hx _),one_pow]
    simp only [PiLp.inner_apply] at hs
    simpa [Fin.sum_univ_two,vector,pow_two] using hs
  obtain ⟨k,hpk,hk,hN⟩ := curvature hn hpn hu
  have hd (s : ℝ) : HasDerivAt (w.path x) (rotate (N s)) s := by
    apply (w.curve x s).congr_deriv
    apply vectorEquiv.injective
    simp only [vectorEquiv_apply,w.vector_field (w.on_wall hx _),← he]
    ext i
    fin_cases i <;> simp [vector,rotate]
  let f : Frame L := ⟨w.path x,N,k,hL,hp,hpn,hpk,hu,hd,hN,hk⟩
  exact ⟨L,f,⟨x,rfl⟩,he,Subset.antisymm
    (fun _ hy => w.transitive hc hx hy) (range_subset_iff.mpr (w.on_wall hx)),hi⟩

theorem WallOrbit.shift (r : WallOrbit w f) {s t : ℝ} (he : f.point s = f.point t)
    (u d : ℝ) : f.chart (u+(s-t)) d = f.chart u d := by
  have hh : f.point (u+(s-t)) = f.point u := by
    obtain ⟨x,hx⟩ := r.runs
    rw [hx] at he ⊢
    rw [show u+(s-t) = (u-t)+s by ring,w.path_add,he,← w.path_add,sub_add_cancel]
  have hn : f.n (u+(s-t)) = f.n u :=
    vectorEquiv.injective (by rw [vectorEquiv_apply,vectorEquiv_apply,r.normal,r.normal,hh])
  rw [Frame.chart,Frame.chart,hh,hn]

end SingleControl.Cone.Rough
