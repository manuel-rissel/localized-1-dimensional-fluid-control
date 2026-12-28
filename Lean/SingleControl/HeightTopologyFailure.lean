module
public import SingleControl.HeightTopologyRank
public import SingleControl.FoldRigidity

/-! # The exact obstruction when both elementary tests fail -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open SingleControl.Reflection LocalizedBoundary
variable {a b : ℝ}

theorem has_strip (p : Densities c) : ∃ a b, Strip p a b := by
  obtain ⟨x,_,_,ht,hr,_⟩ := regular_level p (inlet_trace p) (standard_overlap p)
  obtain ⟨B⟩ := regular_band p ht hr
  refine ⟨B.low,B.high,⟨B.centre.1.trans B.centre.2,fun _ hu => B.positive.trans hu.1,
    B.regular,?_⟩⟩
  intro u hu
  obtain ⟨v,hv,hv'⟩ := exists_between hu.2
  refine ⟨B.a ⟨x,rfl⟩ v,?_⟩
  rw [B.right v ⟨hu.1.trans hv,hv'⟩]
  exact hv

theorem mirrored_slope {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (he : ∀ x, f (c.L-x) = f x) (x : ℝ) : deriv f (c.L-x) = -deriv f x := by
  have hd := ((h (c.L-x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub c.L)).deriv
  have hu : f ∘ (fun x => c.L-x) = f := funext he
  rw [hu] at hd
  linarith

theorem Strip.odd (h : Strip p a b) (q : tests a b)
    (he : ∀ x, p.u (c.L-x) = p.u x) (x : ℝ) :
    h.lift q (c.L-x) = -h.lift q x := by
  have hd := mirrored_slope (c := c) (p.smooth_u.differentiable (by simp)) he x
  rw [h.lift_eq,h.lift_eq,he,hd,abs_neg,neg_mul,div_neg_eq_neg_div]

theorem Strip.symmetry (h : Strip p a b) (q : tests a b) (S : Mirror) :
    Geometric S p (h.lift q) ↔ Geometric S p 0 := by
  constructor
  · intro hS
    refine ⟨hS.maps,fun x hx => ?_⟩
    obtain ⟨y,hy,he,hf,_⟩ := hS.pointwise x hx
    exact ⟨y,hy,he,hf,neg_zero.symm⟩
  intro hS
  have he := (hS.parity (show Trace c 0 from ⟨contDiff_const,fun _ _ => rfl⟩)).1
  refine ⟨hS.maps,?_⟩
  intro x hx
  obtain ⟨hy,hξ,hf,_⟩ := hS.arclength x hx
  refine ⟨_,hy,hξ,hf,?_⟩
  rcases hx with hx|hx
  · rw [flip_in hx,h.odd q he]
  have ht := signal_trace (h.lift q)
  rw [flip_out hx,ht.off x (fun hh => (hh.2.trans c.gap).not_ge hx.1.le),
    ht.off _ (fun hh => (hh.2.trans c.gap).not_ge (le_sub_iff_add_le.mpr
      (add_le_add_right hx.2.le c.d))),neg_zero]

theorem Strip.reflection_iff (h : Strip p a b) (q : tests a b) :
    NoReflection p (h.lift q) ↔ NoReflection p 0 := by
  rw [noReflection_iff,noReflection_iff]
  apply not_congr
  exact exists_congr (fun S =>
    ⟨fun hS => ((h.symmetry q S).mp hS.geometric).symmetric,
     fun hS => ((h.symmetry q S).mpr hS.geometric).symmetric⟩)

theorem Strip.obstruction (dom : Domain Ω Γ) (h : Strip p a b) (q : tests a b) (hn : q ≠ 0) :
    (NoReflection p 0 ↔ LocalSaturation dom p (h.lift q)) ∧
    (NoReflection p 0 ↔ Steering p (h.lift q)) ∧
    (NoReflection p 0 ↔ FromRest dom p (h.lift q)) := by
  rw [← h.reflection_iff q]
  apply reflection_criterion dom (signal_trace (h.lift q))
  exact h.overlap q (fun hq => hn (h.injective (hq.trans (map_zero h.lift).symm)))

theorem Strip.asymmetric (dom : Domain Ω Γ) (h : Strip p a b) (q : tests a b) (hn : q ≠ 0)
    (ha : ¬ ∀ x, p.u (c.L-x) = p.u x) :
    LocalSaturation dom p (h.lift q) ∧ Steering p (h.lift q) := by
  have h₀ : NoReflection p 0 := noReflection_iff.mpr fun ⟨_,hS⟩ =>
    ha (hS.geometric.parity (show Trace c 0 from ⟨contDiff_const,fun _ _ => rfl⟩)).1
  exact ⟨(h.obstruction dom q hn).1.mp h₀,(h.obstruction dom q hn).2.1.mp h₀⟩

end SingleControl.HeightTopology
