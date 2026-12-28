module
public import SingleControl.InletVariation
public import SingleControl.HeightTrace

/-! # Perturb a density while preserving a complete regular fibre

Multiplication by 1 + a(f − t)b preserves every point of the fibre at t
and creates no new points for a positive. The normalization simply
rescales the chosen height. -/

@[expose] public noncomputable section
namespace SingleControl.Inlet
open Set Filter Planar.ArcControl LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c} {φ : ℝ → ℝ}
    {a t : ℝ} {b : ℝ → ℝ}

private theorem avoid_weight {w : ℝ} (hw : w ≠ 0) (ht : 0 < t) (v : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), (1 + a * t)^2 * w ≠ v := by
  by_cases he : w = v
  · subst v
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hp := mul_pos (show 0 < a from ha) ht
    intro h
    have hh := mul_right_cancel₀ hw (h.trans (one_mul w).symm)
    nlinarith [sq_nonneg (a*t)]
  have hc : Continuous (fun a : ℝ => (1 + a * t)^2 * w) :=
    ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).mul continuous_const
  exact (hc.continuousAt.eventually_ne (x := 0) (y := v) (by simpa using he)).filter_mono
    nhdsWithin_le_nhds

def slopeFactor (p : Densities c) (t : ℝ) (b : ℝ → ℝ) (x : ℝ) := (p.u x - t) * b x

theorem slopeFactor_smooth (p : Densities c) (t : ℝ) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (slopeFactor p t b) := (p.smooth_u.sub contDiff_const).mul hb

theorem preserve_fibre (ha : 0 < a) (hb : ∀ y, 0 ≤ b y)
    (hm : 0 < mass p (slopeFactor p t b) a)
    (hr : r.u = fun y => changed p (slopeFactor p t b) a y / mass p (slopeFactor p t b) a)
    (x : ℝ) : r.u x = t / mass p (slopeFactor p t b) a ↔ p.u x = t := by
  have hp : 0 < 1 + a * b x * p.u x :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg ha.le (hb x)) (inlet_nonneg p _))
  have he : changed p (slopeFactor p t b) a x - t =
      (p.u x - t) * (1 + a * b x * p.u x) := by unfold changed slopeFactor; ring
  rw [hr, div_left_inj' hm.ne', ← sub_eq_zero,he,mul_eq_zero]
  exact or_iff_left hp.ne' |>.trans sub_eq_zero

theorem rescale_slope (hb : ContDiff ℝ ∞ b)
    (hr : r.u = fun y => changed p (slopeFactor p t b) a y / mass p (slopeFactor p t b) a)
    {x : ℝ} (hx : p.u x = t) :
    deriv r.u x = (1 + a * b x * t) * deriv p.u x / mass p (slopeFactor p t b) a := by
  have hd : deriv (slopeFactor p t b) x = deriv p.u x * b x := by
    have h := (((p.smooth_u.differentiable (by simp) x).hasDerivAt.sub_const t).mul
      (hb.differentiable (by simp) x).hasDerivAt).deriv
    simp only [hx,sub_self,zero_mul,add_zero] at h
    exact h
  rw [variation_deriv p (slopeFactor_smooth p t hb) hr,hd]
  have hz : slopeFactor p t b x = 0 := by simp [slopeFactor,hx]
  rw [hz,hx]
  ring

theorem rescale_weight (ha : 0 < a) (ht : 0 < t)
    (hb : ContDiff ℝ ∞ b) (hn : ∀ y, 0 ≤ b y)
    (hm : 0 < mass p (slopeFactor p t b) a)
    (hr : r.u = fun y => changed p (slopeFactor p t b) a y / mass p (slopeFactor p t b) a)
    {x : ℝ} (hx : p.u x = t) :
    weight r φ x = (1 + a * b x * t)^2 * weight p φ x / (mass p (slopeFactor p t b) a)^2 := by
  have hp : 0 < 1 + a * b x * t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg ha.le (hn x)) ht.le)
  unfold weight
  rw [rescale_slope hb hr hx,abs_div,abs_mul,abs_of_pos hm,abs_of_pos hp]
  ring

/-- Every overlapping profile admits a fixed direction of variation
along which all sufficiently small positive parameters pass the test. -/
theorem height_variations (hφ : Trace c φ) (ho : Overlap p φ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 c.L ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < mass p g a ∧ ∃ r : Densities c,
        r.v = p.v ∧ (r.u = fun y => changed p g a y / mass p g a) ∧ HeightTest r φ := by
  obtain ⟨x,_,hne,ht,hr,_⟩ := regular_level p hφ ho
  let t := p.u x
  let i : Fibre p t := ⟨x,rfl⟩
  let _ : Fintype (Fibre p t) := (finite_level p ht hr).fintype
  obtain ⟨B,hb,hj⟩ := isolating_bump ht hr i
  have hw : weight p φ x ≠ 0 :=
    mul_ne_zero (mul_ne_zero hne (hr x rfl)) (abs_ne_zero.mpr (hr x rfl))
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j : Fibre p t,
      (1 + a * t)^2 * weight p φ x ≠ weight p φ j.val :=
    eventually_all.mpr (fun j => avoid_weight hw ht _)
  let g := slopeFactor p t B
  have hg : ContDiff ℝ ∞ g := slopeFactor_smooth p t B.contDiff
  refine ⟨g,hg,tsupport_mul_subset_right.trans hb,?_⟩
  filter_upwards [ha,(variations p hg).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a he hv hpos
  obtain ⟨hm,r,ho',hu⟩ := hv
  have hp : 0 < a := hpos
  have hn : ∀ y, 0 ≤ B y := fun _ => B.nonneg
  have hf := preserve_fibre hp hn hm hu
  have hdr : Regular r (t / mass p g a) := by
    intro y hy
    have hy' := (hf y).mp hy
    rw [rescale_slope B.contDiff hu hy']
    exact div_ne_zero (mul_ne_zero (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg hp.le (hn y)) ht.le)).ne' (hr y hy')) hm.ne'
  let k : Fibre r (t / mass p g a) := ⟨x,(hf x).mpr rfl⟩
  have hx : deriv r.u x ≠ 0 := hdr x k.property
  refine ⟨hm,r,ho',hu,_,div_pos ht hm,hdr,k,
    mul_ne_zero (mul_ne_zero hne hx) (abs_ne_zero.mpr hx),fun j hne' h => ?_⟩
  let z : Fibre p t := ⟨j.val,(hf j.val).mp j.property⟩
  have hne'' : i ≠ z := fun h' => hne' (Subtype.ext (show i.val = z.val from congrArg Subtype.val h'))
  have h₀ : B z.val = 0 := image_eq_zero_of_notMem_tsupport (hj z hne'')
  have h₁ : B x = 1 := B.eventuallyEq_one.eq_of_nhds
  change weight r φ x = weight r φ z.val at h
  rw [rescale_weight hp ht B.contDiff hn hm hu (show p.u x = t from rfl),
      rescale_weight hp ht B.contDiff hn hm hu z.property,h₀,h₁,
      div_left_inj' (pow_ne_zero _ hm.ne')] at h
  exact he z (by simpa only [mul_one,mul_zero,zero_mul,add_zero,one_pow,one_mul] using h)

end SingleControl.Inlet
