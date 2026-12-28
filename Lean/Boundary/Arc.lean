module

public import Boundary.Statement
public import Boundary.Transit
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An oriented arclength chart inside the control arc

At one control point, use the defining function and the projection onto the
tangent at the point as local coordinates. The projection increases in the
positive boundary direction. A second inverse, now in one variable, replaces
that projection by arclength.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary
open Set Filter MeasureTheory Spatial
open scoped ContDiff Topology InnerProductSpace

namespace Arc

/-- The smooth inverse near the centre of a planar chart. -/
theorem inverse_near {F : Plane → Plane} {z : Plane} (hF : ContDiff ℝ ∞ F)
    (hdet : LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0) :
    ∃ g : Plane → Plane, g (F z) = z ∧
      ∀ᶠ y in 𝓝 (F z), F (g y) = y ∧ ContDiffAt ℝ ∞ g y := by
  let A := (fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero hdet
  have hd : HasFDerivAt F (A : Plane →L[ℝ] Plane) z := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F z from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hF.contDiffAt.toOpenPartialHomeomorph F hd hn
  have ht : F z ∈ e.target := hF.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd hn
  have hz : e.symm (F z) = z :=
    e.left_inv (hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn)
  have hi : (fderiv ℝ F z).IsInvertible := ⟨A, hd.fderiv.symm⟩
  have hy : ∀ᶠ y in 𝓝 (F z), (fderiv ℝ F (e.symm y)).IsInvertible := by
    have hg : Tendsto e.symm (𝓝 (F z)) (𝓝 z) := by
      simpa only [hz] using (e.continuousAt_symm ht).tendsto
    exact hg.eventually ((hF.continuous_fderiv (by simp)).continuousAt.eventually
      hi.eventually_nhds)
  refine ⟨e.symm, hz, ?_⟩
  filter_upwards [e.open_target.eventually_mem ht, hy] with y hyt hiy
  obtain ⟨B,hB⟩ := hiy
  have hB' : HasFDerivAt F (B : Plane →L[ℝ] Plane) (e.symm y) := by
    rw [hB]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  exact ⟨e.right_inv hyt, e.contDiffAt_symm hyt hB' hF.contDiffAt⟩

/-- At every point with first coordinate zero the defining function
vanishes. Negative first coordinates approach it from within the domain. -/
theorem zero_frontier {Ω : Set Plane} {ρ : Plane → ℝ} {g : Plane → Plane}
    {t : ℝ} (hg : ContinuousAt g (0,t))
    (hρ : ∀ᶠ u in 𝓝 ((0,t) : Plane), ρ (g u) = u.1)
    (hw : ∀ᶠ x in 𝓝 (g (0,t)), x ∈ Ω ↔ ρ x < 0) :
    g (0,t) ∈ frontier Ω := by
  have hi : Tendsto (fun s : ℝ => (s,t)) (𝓝[<] 0) (𝓝 (0,t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  have hj := hg.tendsto.comp hi
  refine ⟨mem_closure_of_tendsto hj ?_, fun hx => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hi.eventually hρ, hj.eventually hw] with s hs he hw'
    exact hw'.mpr (by rw [Function.comp_apply, he]; exact hs)
  · have h := hw.self_of_nhds.mp (interior_subset hx)
    rw [hρ.self_of_nhds] at h
    exact (lt_irrefl (0 : ℝ)) h

/-- Tangential coordinate measured in the fixed frame at the centre. -/
def projection (v : Vec) : Plane →L[ℝ] ℝ := Transit.dot (-v 1, v 0)

def detFactor (v w : Vec) : ℝ := v 0 * w 0 + v 1 * w 1

theorem detFactor_pos {v : Vec} (hv : v ≠ 0) : 0 < detFactor v v := by
  unfold detFactor
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro hz
      apply hv
      ext i
      fin_cases i <;> simp [h, hz]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem vector_smul (r : ℝ) (u : Plane) : vector (r • u) = r • vector u := by
  simp [vector, smul_add, smul_smul]

theorem turn_norm (v : Vec) : ‖turn v‖ = ‖v‖ := by
  have h : ‖turn v‖^2 = ‖v‖^2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem tangent {ρ : Plane → ℝ} {z : Plane} {v : Vec} {u : Plane}
    (hρ : fderiv ℝ ρ z u = 0) (hp : projection v u = 1)
    (hd : 0 < detFactor v (gradient ρ z)) :
    vector u = (detFactor v (gradient ρ z))⁻¹ • turn (gradient ρ z) := by
  have he : gradient ρ z 0 * u.1 + gradient ρ z 1 * u.2 = 0 := by
    rw [gradient_zero, gradient_one, mul_comm _ u.1, mul_comm _ u.2,
      ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simpa using hρ
  change -v 1 * u.1 + v 0 * u.2 = 1 at hp
  rw [eq_inv_smul_iff₀ hd.ne']
  ext i
  fin_cases i
  · simp [vector, detFactor, -gradient_zero, -gradient_one]
    linear_combination v 0 * he - (gradient ρ z 1) * hp
  · simp [vector, detFactor, -gradient_zero, -gradient_one]
    linear_combination v 1 * he + (gradient ρ z 0) * hp

theorem detFactor_smooth (v : Vec) : ContDiff ℝ ∞ (detFactor v) := by
  let π (i : Fin 2) : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
  exact (contDiff_const.mul (π 0).contDiff).add (contDiff_const.mul (π 1).contDiff)

variable {Ω Γ : Set Plane}

/-- A local parametrization over an interval where the chosen projection
has positive derivative in the boundary direction. -/
structure Graph (Ω Γ : Set Plane) where
  ρ : Plane → ℝ
  v : Vec
  l : ℝ
  r : ℝ
  γ : ℝ → Plane
  mid : ∃ t : ℝ, t ∈ Ioo l r
  smooth : ContDiff ℝ ∞ ρ
  regular : ∀ t ∈ Ioo l r, ContDiffAt ℝ ∞ γ t
  image : MapsTo γ (Ioo l r) Γ
  level : ∀ t ∈ Ioo l r, ρ (γ t) = 0
  label : ∀ t ∈ Ioo l r, projection v (γ t) = t
  positive : ∀ t ∈ Ioo l r, 0 < detFactor v (gradient ρ (γ t))
  sign : ∀ t ∈ Ioo l r, ∀ᶠ x in 𝓝 (γ t), x ∈ Ω ↔ ρ x < 0

/-- The derivative of the defining function and tangential coordinate
is invertible since its determinant is the squared length of the gradient. -/
theorem coordinate_invertible {z : Plane} {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hn : gradient ρ z ≠ 0) :
    LinearMap.det (fderiv ℝ (fun x => (ρ x, projection (gradient ρ z) x)) z).toLinearMap ≠ 0 := by
  let v := gradient ρ z
  let F : Plane → Plane := fun x => (ρ x, projection v x)
  have hd : HasFDerivAt F ((fderiv ℝ ρ z).prod (projection v)) z :=
    (hρ.differentiable (by simp) z).hasFDerivAt.prodMk (projection v).hasFDerivAt
  have hdet : LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0 := by
    rw [hd.fderiv, Transit.det_columns]
    have hv : 0 < detFactor v v := detFactor_pos hn
    have he : Transit.area (((fderiv ℝ ρ z).prod (projection v)) (1,0))
        (((fderiv ℝ ρ z).prod (projection v)) (0,1)) = detFactor v v := by
      simp [Transit.area, projection, Transit.dot, detFactor, v]
    exact he ▸ hv.ne'
  exact hdet

/-- A defining function at one point suffices. The inverse also proves
that the image of the zero level is in the topological frontier. -/
theorem graph (h : Domain Ω Γ) : Nonempty (Graph Ω Γ) := by
  obtain ⟨U,hu,hΓ⟩ := h.arc
  obtain ⟨z,hz⟩ := h.accessible
  rw [hΓ] at hz
  obtain ⟨ρ,hρ, hzero, hn, hsign⟩ := h.smooth z hz.2
  let v := gradient ρ z
  let F : Plane → Plane := fun x => (ρ x, projection v x)
  have hs : ContDiff ℝ ∞ F := hρ.prodMk (projection v).contDiff
  obtain ⟨g,hg,hgi⟩ := inverse_near hs (coordinate_invertible hρ hn)
  let P : ℝ → Plane := fun t => (0,t)
  let γ := g ∘ P
  have hP : ContDiff ℝ ∞ P := contDiff_const.prodMk contDiff_id
  have hp : P (projection v z) = F z := Prod.ext hzero.symm rfl
  have hlim : Tendsto P (𝓝 (projection v z)) (𝓝 (F z)) := by
    rw [← hp]
    exact hP.continuous.continuousAt.tendsto
  have hγ : Tendsto γ (𝓝 (projection v z)) (𝓝 z) := by
    have hc := hgi.self_of_nhds.2.continuousAt.tendsto.comp hlim
    rwa [hg] at hc
  have hpos : ∀ᶠ x in 𝓝 z, 0 < detFactor v (gradient ρ x) :=
    ((detFactor_smooth v).continuous.comp (continuous_gradient hρ)).continuousAt.eventually
      (lt_mem_nhds (detFactor_pos hn))
  have hev : ∀ᶠ t in 𝓝 (projection v z),
      ContDiffAt ℝ ∞ γ t ∧ γ t ∈ Γ ∧ ρ (γ t) = 0 ∧ projection v (γ t) = t ∧
      0 < detFactor v (gradient ρ (γ t)) ∧
      ∀ᶠ x in 𝓝 (γ t), x ∈ Ω ↔ ρ x < 0 := by
    filter_upwards [hlim.eventually hgi, hlim.eventually hgi.eventually_nhds,
      hγ.eventually (hu.eventually_mem hz.1), hγ.eventually hsign.eventually_nhds,
      hγ.eventually hpos] with t ht hnb hU hwall hpt
    have hf : γ t ∈ frontier Ω :=
      zero_frontier (ρ := ρ) ht.2.continuousAt (hnb.mono (fun u hu => congrArg Prod.fst hu.1)) hwall
    exact ⟨ht.2.comp t hP.contDiffAt, hΓ.symm ▸ (show γ t ∈ U ∩ frontier Ω from ⟨hU,hf⟩),
      congrArg Prod.fst ht.1, congrArg Prod.snd ht.1, hpt, hwall⟩
  obtain ⟨l,r,hm,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  exact ⟨⟨ρ, v, l, r, γ, ⟨_,hm⟩, hρ, fun _ ht => (hi ht).1, fun _ ht => (hi ht).2.1,
    fun _ ht => (hi ht).2.2.1, fun _ ht => (hi ht).2.2.2.1, fun _ ht => (hi ht).2.2.2.2.1,
    fun _ ht => (hi ht).2.2.2.2.2⟩⟩

namespace Graph

variable (G : Graph Ω Γ)

theorem injective : InjOn G.γ (Ioo G.l G.r) := by
  intro t ht u hu he
  exact (G.label t ht).symm.trans ((congrArg _ he).trans (G.label u hu))

theorem gradient_ne (t : ℝ) (ht : t ∈ Ioo G.l G.r) :
    gradient G.ρ (G.γ t) ≠ 0 := by
  intro hz
  have h := G.positive t ht
  simp [hz, detFactor] at h

theorem derivative (t : ℝ) (ht : t ∈ Ioo G.l G.r) :
    vector (deriv G.γ t) =
      (detFactor G.v (gradient G.ρ (G.γ t)))⁻¹ • turn (gradient G.ρ (G.γ t)) := by
  have hd := ((G.regular t ht).differentiableAt (by simp)).hasDerivAt
  have hm := isOpen_Ioo.eventually_mem ht
  have hl : HasDerivAt (G.ρ ∘ G.γ) 0 t := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (hm.mono fun x hx => G.level x hx)
  have hp : HasDerivAt (projection G.v ∘ G.γ) 1 t := (hasDerivAt_id' t).congr_of_eventuallyEq
    (hm.mono fun x hx => G.label x hx)
  exact tangent (((G.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    t hd).unique hl) (((projection G.v).hasFDerivAt.comp_hasDerivAt t hd).unique hp)
    (G.positive t ht)

/-- The integrand for arclength in the linear coordinate. -/
def speed (t : ℝ) : ℝ :=
  ‖gradient G.ρ (G.γ t)‖ / detFactor G.v (gradient G.ρ (G.γ t))

theorem speed_pos (t : ℝ) (ht : t ∈ Ioo G.l G.r) : 0 < G.speed t :=
  div_pos (norm_pos_iff.mpr (G.gradient_ne _ ht)) (G.positive _ ht)

theorem speed_smooth : ContDiffOn ℝ ∞ G.speed (Ioo G.l G.r) := by
  intro t ht
  have h := (smooth_gradient G.smooth).contDiffAt.comp t (G.regular t ht)
  exact ((h.norm ℝ (G.gradient_ne t ht)).div
    ((detFactor_smooth G.v).contDiffAt.comp t h) (G.positive t ht).ne').contDiffWithinAt

/-- The outward unit normal from a single defining function. -/
def normal (t : ℝ) : Vec :=
  ‖gradient G.ρ (G.γ t)‖⁻¹ • gradient G.ρ (G.γ t)

theorem normal_smooth (t : ℝ) (ht : t ∈ Ioo G.l G.r) : ContDiffAt ℝ ∞ G.normal t := by
  have h := (smooth_gradient G.smooth).contDiffAt.comp t (G.regular t ht)
  exact ((h.norm ℝ (G.gradient_ne t ht)).inv (norm_ne_zero_iff.mpr (G.gradient_ne _ ht))).smul h

theorem normal_unit (t : ℝ) (ht : t ∈ Ioo G.l G.r) : ‖G.normal t‖ = 1 := by
  rw [normal, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (G.gradient_ne _ ht))]

theorem oriented (t : ℝ) (ht : t ∈ Ioo G.l G.r) :
    vector (deriv G.γ t) = G.speed t • turn (G.normal t) := by
  rw [G.derivative t ht, normal, map_smul, smul_smul, speed,
    div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (G.gradient_ne _ ht)),
    mul_one]

end Graph

/-- A smooth primitive on the open parameter interval. -/
theorem primitive {l r t₀ : ℝ} (h₀ : t₀ ∈ Ioo l r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo l r)) :
    ∃ S : ℝ → ℝ, ContDiffOn ℝ ∞ S (Ioo l r) ∧ ∀ t ∈ Ioo l r, HasDerivAt S (f t) t := by
  let S (t : ℝ) := ∫ s in t₀..t, f s
  have hd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt S (f t) t := by
    have h := hf.continuousOn
    exact intervalIntegral.integral_hasDerivAt_right
      (h.mono (ordConnected_Ioo.uIcc_subset h₀ ht)).intervalIntegrable
      (h.stronglyMeasurableAtFilter isOpen_Ioo t ht) (h.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact ⟨S, (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      hf.congr fun t ht => (hd t ht).deriv⟩, hd⟩

/-- Compress a fixed five-unit parameter interval into an interval of
arclength on which the primitive is invertible. -/
theorem reparametrize {l r t₀ : ℝ} (h₀ : t₀ ∈ Ioo l r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo l r)) (hp : ∀ t ∈ Ioo l r, 0 < f t) :
    ∃ (w : ℝ) (a : ℝ → ℝ), 0 < w ∧ InjOn a (Ioo 0 5) ∧ MapsTo a (Ioo 0 5) (Ioo l r) ∧
    ∀ y ∈ Ioo (0:ℝ) 5, ContDiffAt ℝ ∞ a y ∧ HasDerivAt a ((f (a y))⁻¹ * w) y := by
  obtain ⟨S,hS,hd⟩ := primitive h₀ hf
  have hsm := hS.contDiffAt (isOpen_Ioo.mem_nhds h₀)
  have hfd := (hd t₀ h₀).hasFDerivAt_equiv (hp t₀ h₀).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hsm.toOpenPartialHomeomorph S hfd hn
  have ht : S t₀ ∈ e.target := hsm.image_mem_toOpenPartialHomeomorph_target hfd hn
  have ha : e.symm (S t₀) = t₀ := e.left_inv (hsm.mem_toOpenPartialHomeomorph_source hfd hn)
  have hu : ∀ᶠ x in 𝓝 (S t₀), x ∈ e.target ∧ e.symm x ∈ Ioo l r :=
    (e.open_target.eventually_mem ht).and
      ((e.continuousAt_symm ht).eventually (isOpen_Ioo.eventually_mem (by rwa [ha])))
  obtain ⟨l',r',hm,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  let w := (r'-l')/5
  have hw : 0 < w := div_pos (sub_pos.mpr (hm.1.trans hm.2)) (by norm_num)
  let z (y : ℝ) := l' + y*w
  have hz (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
      z y ∈ e.target ∧ e.symm (z y) ∈ Ioo l r := by
    apply hi
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hy.1 hw)
    · have hh := mul_lt_mul_of_pos_right hy.2 hw
      unfold z w at *
      linarith
  refine ⟨w, e.symm ∘ z, hw, ?_, fun y hy => (hz y hy).2, ?_⟩
  · intro x hx y hy hxy
    have h := e.symm.injOn (hz x hx).1 (hz y hy).1 hxy
    exact mul_right_cancel₀ hw.ne' (add_left_cancel h)
  · intro y hy
    obtain ⟨hmem,hpos⟩ := hz y hy
    have h₁ := hd _ hpos
    have h₂ := (hp _ hpos).ne'
    have h₃ := e.contDiffAt_symm_deriv h₂ hmem h₁ (hS.contDiffAt (isOpen_Ioo.mem_nhds hpos))
    have h₄ : ContDiffAt ℝ ∞ z y := contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have h₅ : HasDerivAt z w y := by
      simpa only [one_mul] using ((hasDerivAt_id' y).mul_const w).const_add l'
    exact ⟨h₃.comp y h₄, (e.hasDerivAt_symm hmem h₂ h₁).comp y h₅⟩

end Arc

variable {Ω Γ : Set Plane}

/-- Every nonempty relatively open control set contains a positively
oriented constant-speed chart. Its tangent is L times the positive
quarter-turn of the outward normal. -/
theorem Domain.oriented_chart (h : Domain Ω Γ) :
    ∃ c : Chart Ω Γ, c.Uniform ∧ ∀ y ∈ Ioo (0:ℝ) 5,
      vector (deriv c.ξ y) = c.L • turn (c.n y) := by
  obtain ⟨G⟩ := Arc.graph h
  obtain ⟨t₀,ht₀⟩ := G.mid
  obtain ⟨w,a,hw,ha,hi,hs⟩ := Arc.reparametrize ht₀ G.speed_smooth G.speed_pos
  have hor (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 5) :
      vector (deriv (G.γ ∘ a) y) = w • turn (G.normal (a y)) := by
    have hd := ((G.regular _ (hi hy)).differentiableAt (by simp)).hasDerivAt
    rw [(hd.scomp y (hs y hy).2).deriv, Arc.vector_smul, G.oriented _ (hi hy), smul_smul,
      mul_comm _ w, mul_assoc, inv_mul_cancel₀ (G.speed_pos _ (hi hy)).ne', mul_one]
  have hwall : Γ ⊆ frontier Ω := by
    obtain ⟨U,_,hΓ⟩ := h.arc
    rw [hΓ]
    exact inter_subset_right
  refine ⟨⟨G.γ ∘ a, w, G.normal ∘ a, hw, ?_, G.injective.comp ha hi,
    fun _ => w, fun _ => hw, contDiff_const, fun _ _ => rfl, ?_,
    G.image.comp hi, hwall, ?_, ?_⟩, fun _ => rfl, hor⟩
  · intro y hy
    exact ((G.regular _ (hi hy)).comp y (hs y hy).1).contDiffWithinAt
  · intro y hy
    rw [hor y hy, norm_smul_of_nonneg hw.le, Arc.turn_norm,
      G.normal_unit _ (hi hy), mul_one]
  · intro y hy
    exact ⟨G.ρ, G.smooth, G.level _ (hi hy), G.gradient_ne _ (hi hy), G.sign _ (hi hy), rfl⟩
  · intro y hy
    exact ((G.normal_smooth _ (hi hy)).comp y (hs y hy).1).contDiffWithinAt

theorem Domain.chart (h : Domain Ω Γ) : Nonempty (Chart Ω Γ) :=
  h.oriented_chart.nonempty

end LocalizedBoundary
