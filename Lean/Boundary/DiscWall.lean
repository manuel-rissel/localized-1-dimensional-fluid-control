module
public import Boundary.DiscCayley
public import Boundary.WallOrder

/-!
# Passage from a regular disc map to the wall charts

A point omitted by the closed subarc selects a phase on the unit circle.
The inverse Cayley map then gives a finite real label along the entire
subarc. The horizontal derivative is nonzero by the chain rule. Orientation
and the half-plane mapping property fix the sign of the label derivative.
-/
@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Spatial HalfPlane Complex
open scoped ComplexConjugate

variable {Ω Γ : Set Plane} {d : DiscMap Ω} {c : Chart Ω Γ}

/-- The boundary regularity input for the interior Riemann parametrization. -/
def DiscMap.RegularBoundary (d : DiscMap Ω) : Prop :=
  ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ EqOn f d.g (Metric.ball 0 1) ∧
    BijOn (plane ∘ f) (Metric.sphere 0 1) (frontier Ω) ∧
    ∀ z : ℂ, ‖z‖ = 1 → Function.Injective (fderiv ℝ f z)

namespace HalfPlane

theorem continuous_wall_labels {f : ℂ → Plane} (hf : Continuous f)
    (hb : BijOn f (Metric.sphere 0 1) (frontier Ω))
    (hc : c.Embedded) :
    ∃ (w : ℂ) (s : ℝ → ℝ), ‖w‖ = 1 ∧ Continuous s ∧
      ∀ y ∈ Icc (0:ℝ) 5, f (cayley w (s y)) = c.ξ y := by
  obtain ⟨hξ,_,hm,x,hx,hn⟩ := hc
  let e := hb.equiv f
  have he : Continuous e :=
    (hf.comp continuous_subtype_val).subtype_mk (fun z => hb.mapsTo z.property)
  have : CompactSpace (Metric.sphere (0:ℂ) 1) := isCompact_iff_compactSpace.mp
    (isCompact_sphere _ _)
  let r := he.homeoOfEquivCompactToT2
  have hi (a : frontier Ω) : f (r.symm a).val = a.val :=
    congrArg Subtype.val (r.apply_symm_apply a)
  let w := (r.symm ⟨x,hx⟩).val
  have hw : ‖w‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right,w] using (r.symm ⟨x,hx⟩).property
  let u (t : ℝ) := min (max t 0) 5
  have ht : Continuous u := (continuous_id.max continuous_const).min continuous_const
  have hu (t : ℝ) : u t ∈ Icc (0:ℝ) 5 :=
    ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
  let ξ (t : ℝ) : frontier Ω := ⟨c.ξ (u t),c.wall (hm (hu t))⟩
  have hξ' : Continuous ξ :=
    (hξ.comp_continuous ht hu).subtype_mk fun t => c.wall (hm (hu t))
  let j (t : ℝ) := (r.symm (ξ t)).val
  have hj : Continuous j := continuous_subtype_val.comp (r.symm.continuous.comp hξ')
  have hnorm (t : ℝ) : ‖j t‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right,j] using (r.symm (ξ t)).property
  have hne (t : ℝ) : w ≠ j t := by
    intro h
    apply hn
    exact ⟨u t,hu _,((hi (ξ t)).symm.trans (congrArg f h.symm)).trans (hi ⟨x,hx⟩)⟩
  refine ⟨w,fun t => (uncayley w (j t)).re,hw,?_,?_⟩
  · exact Complex.continuous_re.comp (continuous_const.mul
      ((continuous_const.add hj).div (continuous_const.sub hj)
        (fun t => sub_ne_zero.mpr (hne t))))
  intro y hy
  rw [boundary_inverse hw (hnorm y) (hne y)]
  exact (hi (ξ y)).trans (congrArg c.ξ (by simp [u,max_eq_left hy.1,min_eq_left hy.2]))

/-- The explicit modulus of the derivative is unnecessary. -/
theorem cayley_immersion {w : ℂ} (hw : ‖w‖ = 1) (a : ℝ) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => cayley w t) v a := by
  have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hd := closed_den (z := a) (by simp)
  have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 a := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := a))
  refine ⟨w * ((2*I)/((a:ℂ)+I)^2),mul_ne_zero hn
    (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero _ hd)),?_⟩
  apply (HasDerivAt.const_mul w ((hi.sub_const I).div (hi.add_const I) hd)).congr_deriv
  ring

variable {f : ℂ → ℂ} {w : ℂ}

theorem lifted_immersion (hf : ContDiff ℝ 1 f)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → Function.Injective (fderiv ℝ f z))
    (hw : ‖w‖ = 1) {F : Plane → Plane} (hF : ContDiff ℝ 1 F)
    (he : ∀ t : ℝ, F (t,0) = plane (f (cayley w t))) (a : ℝ) :
    fderiv ℝ F (a,0) (1,0) ≠ 0 := by
  obtain ⟨v,hv,hd⟩ := cayley_immersion hw a
  have h₀ := ((hF.differentiable (by simp) (a,0)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (0:ℝ))))
  have h₁ := plane.hasFDerivAt.comp_hasDerivAt a
    (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt a hd)
  have h₂ : HasDerivAt (fun t : ℝ => F (t,0)) (plane (fderiv ℝ f (cayley w a) v)) a :=
    h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall he)
  rw [h₀.unique h₂]
  intro hz
  exact hv (hn _ (boundary_norm hw a) (plane.injective
    (hz.trans (by rw [map_zero,map_zero]))))

end HalfPlane

/-- From the regular extension on the unit disc choose both charts and
the increasing real coordinate. The second pole is in the gap between
the two supports. -/
theorem DiscMap.wallExtension (hd : d.RegularBoundary) (hc : c.Embedded)
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y)) :
    Nonempty (WallExtension d c) := by
  obtain ⟨f,hf,ha,hb,hn⟩ := hd
  obtain ⟨w,s,hw,hs,hwc⟩ :=
    continuous_wall_labels (plane.continuous.comp hf.continuous) hb hc
  obtain ⟨q,hq,hqe⟩ := cayley_extend w
  let F := realChart (f ∘ q)
  have hF : ContDiff ℝ 1 F :=
    plane.contDiff.comp ((hf.comp hq).comp plane.symm.contDiff)
  have hF' (z : Plane) (hz : 0 ≤ z.2) :
      F z = plane (f (cayley w (plane.symm z))) := by
    change plane (f (q _)) = _
    rw [hqe _ (by simpa [plane] using hz)]
  have hFe : EqOn F (d.chart w) upper := by
    intro z hz
    have hm : 0 < (plane.symm z).im := by
      simpa [plane] using (show 0 < z.2 from hz)
    rw [hF' z (show 0 < z.2 from hz).le,ha ((cayley_bij hw).mapsTo hm)]
    rfl
  have hFr (t : ℝ) : F (t,0) = plane (f (cayley w t)) := by
    rw [hF' _ le_rfl, show plane.symm (t,0) = (t:ℂ) by
      apply plane.injective
      rw [plane.apply_symm_apply]
      rfl]
  have hFc (y : ℝ) (hy : y ∈ Icc (0:ℝ) 5) : F (s y,0) = c.ξ y :=
    (hFr _).trans (hwc y hy)
  have hFs := wallOrder hc ht hF ((d.bijective hw).congr hFe.symm).mapsTo
    (d.conformal hw hFe) (lifted_immersion hf hn hw hF hFr) hs hFc
  obtain ⟨k,hk₁,hk₂⟩ := exists_between
    (hFs (by norm_num) (by norm_num) (show (2:ℝ) < 3 by norm_num))
  obtain ⟨r,hr,hre⟩ := reciprocal_cayley_extend w k
  let G := realChart (f ∘ r)
  have hG : ContDiff ℝ 1 G :=
    plane.contDiff.comp ((hf.comp hr).comp plane.symm.contDiff)
  refine ⟨⟨w,hw,F,G,s,k,hFe,hF,hG,?_,hs,hFs,⟨hk₁,hk₂⟩,
    fun y hy => hFc _ (Ioo_subset_Icc_self hy)⟩⟩
  intro z hz hne
  have h₀ : 0 ≤ (plane.symm z).im := by simpa [plane] using hz
  have h₁ : plane.symm z ≠ 0 := by simpa using hne
  have h₂ : 0 ≤ (invertAt k z).2 := by
    simp only [invertAt,affine,inversion,mul_one]
    exact div_nonneg hz (by positivity)
  rw [hF' _ h₂,invert_complex]
  change plane (f (r _)) = _
  rw [hre _ h₀ h₁]

end LocalizedBoundary
