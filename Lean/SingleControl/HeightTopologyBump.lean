module
public import SingleControl.HeightTopologyPair

/-! # Paired weights and the even part of the trace for a standard bump -/

@[expose] public noncomputable section
namespace SingleControl.HeightTopology
open Set Filter TopologicalSpace Planar.ArcControl LocalizedBoundary.Spatial
open SingleControl.Inlet
open scoped ContDiff Topology Distributions

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p r : Densities c}


open SingleControl.Wall
variable {x y t : ℝ} {φ : ℝ → ℝ}

theorem kernel_ne {x : ℝ} (hx : x ∈ Ioo 0 c.L) : (∫ y, arcKernel 0 c.L y) ≠ 0 := by
  intro h
  have hp := standardBump_pos hx
  rw [standardBump,h,div_zero] at hp
  exact lt_irrefl _ hp

theorem bump_fibre (hp : p.u = standardBump 0 c.L) (hx : x ∈ Ioo 0 c.L)
    (y : ℝ) (he : p.u y = p.u x) : y = x ∨ y = c.L-x := by
  have hy := positive_preimage p (p.in_pos x hx) he
  rw [hp,standardBump,standardBump,div_left_inj' (kernel_ne hx),
    kernel_in hx,kernel_in hy,Real.exp_eq_exp,neg_inj,inv_inj,shape,shape,
    div_left_inj' (pow_ne_zero 2 c.pos.ne')] at he
  have h : (y-x)*(y-(c.L-x)) = 0 := by linarith
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

theorem bump_slope (hp : p.u = standardBump 0 c.L) (hx : x ∈ Ioo 0 c.L)
    (hne : x ≠ c.L-x) : deriv p.u x ≠ 0 := by
  have he : p.u =ᶠ[𝓝 x] (fun y => Real.exp (-(shape c y)⁻¹) / ∫ w, arcKernel 0 c.L w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hp,standardBump,kernel_in hy]
  have hs : HasDerivAt (shape c) ((1*(c.L-x)+x*(-1))/c.L^2) x :=
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub c.L)).div_const _
  have hd := (((hs.inv (shape_pos hx).ne').neg).exp.div_const (∫ w, arcKernel 0 c.L w)).deriv
  simp only [Pi.neg_apply,Pi.inv_apply] at hd
  rw [he.deriv_eq,hd]
  exact div_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr
    (div_ne_zero (neg_ne_zero.mpr (div_ne_zero (by intro h; apply hne; linarith)
      (pow_ne_zero _ c.pos.ne'))) (pow_ne_zero _ (shape_pos hx).ne')))) (kernel_ne hx)

theorem bump_regular (hp : p.u = standardBump 0 c.L) (hx : x ∈ Ioo 0 c.L)
    (hne : x ≠ c.L-x) : Regular p (p.u x) := by
  intro y he
  apply bump_slope hp (positive_preimage p (p.in_pos x hx) he)
  rcases bump_fibre hp hx y he with rfl|rfl
  · exact hne
  intro h
  apply hne
  linarith

theorem bump_pair (hp : p.u = standardBump 0 c.L) (ht : 0 < t)
    (ht' : t < p.u (c.L/2)) :
    Regular p t ∧ ∃ x ∈ Ioo (0:ℝ) (c.L/2), p.u x = t ∧ p.u (c.L-x) = t ∧
      (∀ y, p.u y = t → y = x ∨ y = c.L-x) ∧ deriv p.u (c.L-x) = -deriv p.u x := by
  have h₀ : p.u 0 < t := by rw [p.in_off _ (by simp)]; exact ht
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (half_pos c.pos).le
    p.smooth_u.continuous.continuousOn ⟨h₀,ht'⟩
  have hi : x ∈ Ioo 0 c.L := ⟨hx.1,hx.2.trans (half_lt_self c.pos)⟩
  have hs : ∀ x, p.u (c.L-x) = p.u x := by rw [hp]; exact bump_even c
  subst t
  exact ⟨bump_regular hp hi (by linarith [hx.2]),x,hx,rfl,hs x,bump_fibre hp hi,
    mirrored_slope (c := c) (p.smooth_u.differentiable (by simp)) hs x⟩

theorem odd_excludes (he : ∀ x, p.u (c.L-x) = p.u x)
    (ho : ∀ x, φ (c.L-x) = -φ x) : ¬ HeightTest p φ := by
  rintro ⟨t,_,_,i,hi,hd⟩
  let j : Fibre p t := ⟨c.L-i.val,(he _).trans i.property⟩
  have hn : i ≠ j := by
    intro h
    have h' : i.val = c.L-i.val := congrArg Subtype.val h
    have hz := ho i.val
    rw [← h'] at hz
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hi) (by linarith)
  apply hd j hn
  change weight p φ i.val = weight p φ (c.L-i.val)
  rw [weight,weight,ho,mirrored_slope (c := c) (p.smooth_u.differentiable (by simp)) he,abs_neg,
    neg_mul_neg]

theorem bump_height_iff (hp : p.u = standardBump 0 c.L) (hφ : Trace c φ) :
    HeightTest p φ ↔ ¬ ∀ x, φ (c.L-x) = -φ x := by
  have hs : ∀ x, p.u (c.L-x) = p.u x := by rw [hp]; exact bump_even c
  refine ⟨fun hh ho => odd_excludes hs ho hh,?_⟩
  intro hn
  obtain ⟨w,hw⟩ := not_forall.mp hn
  have hc : Continuous (fun x => φ (c.L-x)) :=
    hφ.smooth.continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨a,b,hab,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_ne_fun hc hφ.smooth.continuous.neg).mem_nhds hw)
  obtain ⟨x,hx,hn'⟩ : ∃ x ∈ Ioo a b, x ≠ c.L-x := by
    by_cases h : w = c.L-w
    · obtain ⟨x,hx,hx'⟩ := exists_between hab.2
      exact ⟨x,⟨hab.1.trans hx,hx'⟩,by linarith⟩
    exact ⟨w,hab,h⟩
  have hn'' : φ (c.L-x) ≠ -φ x := hi hx
  have hxi : x ∈ Ioo 0 c.L := by
    by_contra h
    have h' : c.L-x ∉ Ioo 0 c.L := fun h' => h ⟨by linarith [h'.2],by linarith [h'.1]⟩
    exact hn'' (by rw [hφ.off _ h,hφ.off _ h',neg_zero])
  have hr := bump_regular hp hxi hn'
  refine ⟨_,p.in_pos x hxi,hr,?_⟩
  apply (isolated_pair rfl (hs x) hn' (bump_fibre hp hxi)).mpr
  have hd := hr x rfl
  rw [weight,weight,mirrored_slope (c := c) (p.smooth_u.differentiable (by simp)) hs,abs_neg,Ne,
    mul_left_inj' (abs_ne_zero.mpr hd),mul_neg,← neg_mul,mul_left_inj' hd]
  exact fun h => hn'' (neg_eq_iff_eq_neg.mp h.symm)

end SingleControl.HeightTopology
