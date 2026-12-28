module

public import SingleControl.Selection

/-! # Equal-height coordinates on the standard inlet -/

@[expose] public noncomputable section
namespace SingleControl.Inlet.Band
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Packet
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {t : ℝ}
  (B : Band p t) (i j : Fibre p t) {u l r : ℝ}

def W (u : ℝ) := weight p p.u (B.a i u)

/-- Wall test B_j(X), with the tangential velocity given in arclength. -/
def Xtest (Y : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
  (-deriv p.u (B.a i u) * Y (B.a i u), -u * |deriv p.u (B.a i u)|)

theorem weight_ne (hu : u ∈ Ioo B.low B.high) : B.W i u ≠ 0 := by
  have hd := B.regular u hu _ (B.right u hu i)
  have hp : 0 < p.u (B.a i u) := (B.right u hu i).symm ▸ (B.positive.trans hu.1)
  exact mul_ne_zero (mul_ne_zero hp.ne' hd) (abs_ne_zero.mpr hd)

theorem slope_ne (hu : u ∈ Ioo B.low B.high) : deriv p.u (B.a i u) ≠ 0 :=
  B.regular u hu _ (B.right u hu i)

theorem inverse_slope (hu : u ∈ Ioo B.low B.high) :
    deriv p.u (B.a i u) * deriv (B.a i) u = 1 := by
  have hd := ((B.smooth i).differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hu)
  have hcomp := ((p.smooth_u.differentiable (by simp) (B.a i u)).hasDerivAt).comp u hd.hasDerivAt
  have hi : p.u ∘ B.a i =ᶠ[𝓝 u] id :=
    (isOpen_Ioo.eventually_mem hu).mono fun v hv => B.right v hv i
  exact (hcomp.congr_of_eventuallyEq hi.symm).unique (hasDerivAt_id u)

theorem equal_slopes {Y : ℝ → ℝ} (hu : u ∈ Ioo B.low B.high) (hw : B.W i u = B.W j u)
    (hX : B.Xtest i Y u = B.Xtest j Y u) :
    deriv p.u (B.a i u) = deriv p.u (B.a j u) ∧ Y (B.a i u) = Y (B.a j u) := by
  have hs := (Rigidity.tied_slopes p (inlet_nonneg p) (B.positive.trans hu.1)
    hw (B.weight_ne i hu) (congrArg Prod.snd hX)).1
  have he : -deriv p.u (B.a i u) * Y (B.a i u) = -deriv p.u (B.a j u) * Y (B.a j u) :=
    congrArg Prod.fst hX
  rw [hs] at he
  exact ⟨hs,mul_left_cancel₀ (neg_ne_zero.mpr (B.slope_ne j hu)) he⟩

/-- The sign in the arclength identification is positive. -/
theorem translation {Y : ℝ → ℝ} (hsub : Ioo l r ⊆ Ioo B.low B.high)
    (hw : EqOn (B.W i) (B.W j) (Ioo l r))
    (hX : EqOn (B.Xtest i Y) (B.Xtest j Y) (Ioo l r)) :
    ∃ d : ℝ, ∀ u ∈ Ioo l r, B.a i u = B.a j u + d := by
  have hd (k : Fibre p t) := ((B.smooth k).differentiableOn (by simp)).mono hsub
  obtain ⟨d,h⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    ((hd i).sub (hd j)) (by
      intro u hu
      have hdi := (hd i).differentiableAt (isOpen_Ioo.mem_nhds hu)
      have hdj := (hd j).differentiableAt (isOpen_Ioo.mem_nhds hu)
      have he := (B.equal_slopes i j (hsub hu) (hw hu) (hX hu)).1
      have hi := B.inverse_slope i (hsub hu)
      rw [he] at hi
      have hm := mul_left_cancel₀ (B.slope_ne j (hsub hu))
        (hi.trans (B.inverse_slope j (hsub hu)).symm)
      exact ((hdi.hasDerivAt.sub hdj.hasDerivAt).deriv.trans (sub_eq_zero.mpr hm)))
  exact ⟨d,fun u hu => (sub_eq_iff_eq_add'.mp (h u hu))⟩

theorem W_continuous : ContinuousOn (B.W i) (Ioo B.low B.high) := by
  have hd := p.smooth_u.continuous_deriv (by simp)
  exact ((p.smooth_u.continuous.mul hd).mul hd.abs).comp_continuousOn
    (B.smooth i).continuousOn

theorem X_continuous {Y : ℝ → ℝ} (hY : ContinuousOn Y (Ioo 0 c.L)) :
    ContinuousOn (B.Xtest i Y) (Ioo B.low B.high) := by
  have ha := (B.smooth i).continuousOn
  have hd := (p.smooth_u.continuous_deriv (by simp)).comp_continuousOn ha
  have ht := hY.comp ha (fun u hu => positive_preimage p (B.positive.trans hu.1) (B.right u hu i))
  exact (hd.neg.mul ht).prodMk (continuousOn_id.neg.mul hd.abs)

/-- Wall components of each further probe in the height coordinates. -/
def probe (V : ℝ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (deriv p.u (B.a i u) * (V (B.a i u)).1, |deriv p.u (B.a i u)| * (V (B.a i u)).2)

theorem probe_continuous {V : ℝ → ℝ × ℝ} (hV : ContinuousOn V (Ioo 0 c.L)) :
    ContinuousOn (B.probe i V) (Ioo B.low B.high) := by
  have ha := (B.smooth i).continuousOn
  have hd := (p.smooth_u.continuous_deriv (by simp)).comp_continuousOn ha
  have ht := hV.comp ha (fun u hu => positive_preimage p (B.positive.trans hu.1) (B.right u hu i))
  exact (hd.mul ht.fst).prodMk (hd.abs.mul ht.snd)

variable {P : Type} {V : P → ℝ → ℝ × ℝ} {Y : ℝ → ℝ}

def Tied (Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ) (L : Finset P) (s : ℝ) : Prop :=
  B.W i s = B.W j s ∧ B.Xtest i Y s = B.Xtest j Y s ∧
    ∀ k ∈ L, B.probe i (V k) s = B.probe j (V k) s

structure Copies (Y : ℝ → ℝ) (V : P → ℝ → ℝ × ℝ) (l r : ℝ) : Prop where
  offset : ∃ d, ∀ s ∈ Ioo l r, B.a i s = B.a j s + d
  slopes : ∀ s ∈ Ioo l r, deriv p.u (B.a i s) = deriv p.u (B.a j s)
  tangential : ∀ s ∈ Ioo l r, Y (B.a i s) = Y (B.a j s)
  all_probes : ∀ s ∈ Ioo l r, ∀ k, V k (B.a i s) = V k (B.a j s)

theorem Copies.tied (h : B.Copies i j Y V l r) (L : Finset P) (hu : u ∈ Ioo l r)
    (hs : Ioo l r ⊆ Ioo B.low B.high) : B.Tied i j Y V L u := by
  have he := h.slopes u hu
  refine ⟨?_,?_,fun k _ => ?_⟩
  · simp only [W,weight,B.right u (hs hu),he]
  · simp only [Xtest,he,h.tangential u hu]
  · simp only [probe,he,h.all_probes u hu k]

/-- Test a finite family once. Further probes cannot shrink any class
on the resulting subband. This also gives the weight-only dichotomy. -/
theorem standard_selection (hY : ContinuousOn Y (Ioo 0 c.L))
    (hV : ∀ k, ContinuousOn (V k) (Ioo 0 c.L)) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ Ioo B.low B.high ∧ ∃ L : Finset P, ∀ i j,
      (EqOn (B.W i) (B.W j) (Ioo l r) ∨ ∀ s ∈ Ioo l r, B.W i s ≠ B.W j s) ∧
      ∀ s ∈ Ioo l r, B.Tied i j Y V L s ↔ B.Copies i j Y V l r := by
  let _ : Fintype (Fibre p t) :=
    (finite_level p (B.positive.trans B.centre.1) (B.regular t B.centre)).fintype
  obtain ⟨l,r,hlr,hs,L,_,h⟩ := stable isOpen_Ioo ⟨t,B.centre⟩ B.W_continuous
    (fun j => B.X_continuous j hY) (fun k j => B.probe_continuous j (hV k))
  refine ⟨l,r,hlr,hs,L,fun i j => ⟨(h i j).1,fun s hu => ⟨?_,fun hc =>
    Copies.tied B i j hc _ hu hs⟩⟩⟩
  rintro ⟨hw,hX,hv⟩
  obtain ⟨hw',hX',hv'⟩ := h i j
  have ew := hw'.resolve_right (fun hh => hh s hu hw)
  have ex := hX'.resolve_right (fun hh => hh s hu hX)
  have he u h := B.equal_slopes i j (hs (show u ∈ Ioo l r from h)) (ew h) (ex h)
  refine ⟨B.translation i j hs ew ex,fun u h => (he u h).1,fun u h => (he u h).2,?_⟩
  intro u hu' k
  have hp : B.probe i (V k) u = B.probe j (V k) u := hv'.complete hu hv k hu'
  simp only [probe,(he u hu').1,Prod.mk.injEq] at hp
  have hn := B.slope_ne j (hs hu')
  exact Prod.ext (mul_left_cancel₀ hn hp.1) (mul_left_cancel₀ (abs_ne_zero.mpr hn) hp.2)

end SingleControl.Inlet.Band
