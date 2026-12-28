module
public import Boundary.GreenPatch
public import Boundary.GreenOrientation

/-!
# Positive wall coordinates for Green's formula

Use the defining function as transverse coordinate. A fixed tangential
projection suffices at a general wall point. On the control arc the second
coordinate must also recover the given arclength label.
-/

@[expose] public noncomputable section
namespace LocalizedBoundary.Green
open Set Spatial Filter
open scoped Topology ContDiff
variable {Ω Γ : Set Plane}

private theorem smooth_inverse {F : Plane → Plane} {z : Plane}
    (hF : ContDiff ℝ ∞ F) (hd : 0 < (fderiv ℝ F z).det) :
    ∃ B : Plane → Plane, ContDiff ℝ ∞ B ∧
      (∀ᶠ y in 𝓝 (F z), F (B y) = y) ∧ ∀ᶠ x in 𝓝 z, B (F x) = x := by
  obtain ⟨g,he,hi⟩ := Arc.inverse_near hF (z := z) hd.ne'
  obtain ⟨V,hV,hvo,hvz⟩ := mem_nhds_iff.mp hi
  have hs : ContDiffOn ℝ ∞ g V := fun _ hx => (hV hx).2.contDiffWithinAt
  obtain ⟨U,huo,huz,huc,huk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hvo (singleton_subset_iff.mpr hvz)
  obtain ⟨a,ha,_,_,hea,_⟩ := smooth_restriction huk hvo huc hs.fst
  obtain ⟨b,hb,_,_,heb,_⟩ := smooth_restriction huk hvo huc hs.snd
  let B : Plane → Plane := fun x => (a x,b x)
  have hB : B =ᶠ[𝓝 (F z)] g :=
    (huo.eventually_mem (singleton_subset_iff.mp huz)).mono fun _ hx =>
      Prod.ext (hea (subset_closure hx)) (heb (subset_closure hx))
  have hr : ∀ᶠ y in 𝓝 (F z), F (B y) = y := by
    filter_upwards [hB,hi] with y hy h using (congrArg F hy).trans h.1
  have hsB : ContDiff ℝ ∞ B := ha.prodMk hb
  refine ⟨B,hsB,hr,?_⟩
  let A := (fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero hd.ne'
  have hA : HasFDerivAt F (A : Plane →L[ℝ] Plane) z := by
    rw [show (A : Plane →L[ℝ] Plane) = fderiv ℝ F z from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
    exact (hF.differentiable (by simp) z).hasFDerivAt
  have hL := (hF.contDiffAt.hasStrictFDerivAt' hA (by simp)).eventually_left_inverse
  have hT : Tendsto B (𝓝 (F z)) (𝓝 z) := by
    simpa only [hB.self_of_nhds, he] using hsB.continuous.tendsto (F z)
  have ht := hF.continuous.tendsto z
  filter_upwards [hL,(hT.comp ht).eventually hL,ht.eventually hr] with x h₁ h₂ h₃
  simp only [Function.comp_apply,h₃,h₁] at h₂
  exact h₂.symm

private theorem positive_inverse {F B : Plane → Plane} {x : Plane}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hd : 0 < (fderiv ℝ F x).det) (hl : ∀ᶠ z in 𝓝 x, B (F z) = z) :
    ∀ᶠ y in 𝓝 (F x), 0 < (fderiv ℝ B y).det := by
  have hc : Continuous (fun y => (fderiv ℝ B y).det) :=
    ContinuousLinearMap.continuous_det.comp (hB.continuous_fderiv (by simp))
  have h₀ : B ∘ F =ᶠ[𝓝 x] id := hl
  have h : (fderiv ℝ B (F x)).det * (fderiv ℝ F x).det = 1 := by
    have he := h₀.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (hB.differentiable (by simp) _) (hF.differentiable (by simp) _),
      (hasFDerivAt_id _).fderiv] at he
    change LinearMap.det (fderiv ℝ B (F x)).toLinearMap *
      LinearMap.det (fderiv ℝ F x).toLinearMap = 1
    rw [← LinearMap.det_comp]
    change LinearMap.det ((fderiv ℝ B (F x)).comp (fderiv ℝ F x)).toLinearMap = 1
    rw [he]
    exact LinearMap.det_id
  have hp : 0 < (fderiv ℝ B (F x)).det :=
    pos_of_mul_pos_left (zero_lt_one.trans_eq h.symm) hd.le
  exact hc.continuousAt.eventually (lt_mem_nhds hp)

private theorem patch_of_map {F : Plane → Plane} {x : Plane}
    (hF : ContDiff ℝ ∞ F) (hd : 0 < (fderiv ℝ F x).det)
    (hside : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ (F z).1 < 0)
    {P : Plane → Prop} (hP : ∀ᶠ z in 𝓝 x, P z) :
    ∃ p : Patch Ω, p.F = F ∧ x ∈ p.U ∧ ∀ z ∈ p.U, P z := by
  obtain ⟨B,hB,hr,hl⟩ := smooth_inverse hF hd
  have hj := positive_inverse hF hB hd hl
  obtain ⟨W,hw,hwo,hx⟩ := mem_nhds_iff.mp (hl.and (hside.and hP))
  have ht : Tendsto B (𝓝 (F x)) (𝓝 x) := by
    simpa only [hl.self_of_nhds] using hB.continuous.tendsto (F x)
  obtain ⟨V,hv,hvo,hfx⟩ := mem_nhds_iff.mp
    (hr.and (hj.and (ht.eventually (hwo.eventually_mem hx))))
  let U := W ∩ F ⁻¹' V
  have hback : MapsTo B V U := fun y hy =>
    ⟨(hv hy).2.2,show F (B y) ∈ V from (hv hy).1.symm ▸ hy⟩
  have hw' : ∀ z ∈ V, z.1 = 0 → B z ∈ frontier Ω := by
    rintro ⟨s,t⟩ hz h
    change s = 0 at h
    subst s
    apply Arc.zero_frontier (ρ := fun z => (F z).1) hB.continuous.continuousAt
    · exact (hvo.eventually_mem hz).mono fun _ hy => congrArg Prod.fst (hv hy).1
    · exact (hwo.eventually_mem (hv hz).2.2).mono fun _ hy => (hw hy).2.1
  have hs (z : Plane) (hz : z ∈ V) : B z ∈ Ω ↔ z.1 < 0 := by
    rw [(hw (hv hz).2.2).2.1,(hv hz).1]
  exact ⟨⟨F,B,U,V,hwo.inter (hvo.preimage hF.continuous),hvo,hF,hB,
      fun _ hy => hy.2,hback,fun _ hy => (hw hy.1).1,fun _ hy => (hv hy).1,
      hs,hw',fun _ hy => (hv hy).2.1⟩,rfl,⟨hx,hfx⟩,fun _ hy => (hw hy.1).2.2⟩

theorem wall_patch (dom : Domain Ω Γ) {x : Plane} (hx : x ∈ frontier Ω) :
    ∃ p : Patch Ω, x ∈ p.U := by
  obtain ⟨ρ,hρ,_,hn,hs⟩ := dom.smooth x hx
  let v := gradient ρ x
  let F : Plane → Plane := fun z => (ρ z,Arc.projection v z)
  have hsF : ContDiff ℝ ∞ F := hρ.prodMk (Arc.projection v).contDiff
  have hd : HasFDerivAt F ((fderiv ℝ ρ x).prod (Arc.projection v)) x :=
    (hρ.differentiable (by simp) x).hasFDerivAt.prodMk (Arc.projection v).hasFDerivAt
  have hdet : 0 < (fderiv ℝ F x).det := by
    change 0 < LinearMap.det (fderiv ℝ F x).toLinearMap
    rw [hd.fderiv,Transit.det_columns]
    have he : Transit.area (((fderiv ℝ ρ x).prod (Arc.projection v)) (1,0))
        (((fderiv ℝ ρ x).prod (Arc.projection v)) (0,1)) = Arc.detFactor v v := by
      simp [Transit.area, Arc.projection, Transit.dot, Arc.detFactor, v]
    rw [he]
    exact Arc.detFactor_pos hn
  obtain ⟨p,_,hp,_⟩ := patch_of_map (P := fun _ => True) hsF hdet hs (Eventually.of_forall fun _ => trivial)
  exact ⟨p,hp⟩

/-- Wall coordinates whose second component is the prescribed arc parameter. -/
theorem arc_patch {c : Chart Ω Γ}
    (ht : ∀ y ∈ Ioo (0:ℝ) 5, vector (deriv c.ξ y) = c.rate y • turn (c.n y))
    {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 5) :
    ∃ p : Patch Ω, c.ξ y ∈ p.U ∧ ∀ z ∈ p.U, z ∈ frontier Ω →
      (p.F z).1 = 0 ∧ (p.F z).2 ∈ Ioo (0:ℝ) 5 ∧ c.ξ (p.F z).2 = z := by
  obtain ⟨ρ,hρ,_,hn,hs,he⟩ := c.normal y hy
  obtain ⟨k,hk⟩ := c.coordinate_near hy
  obtain ⟨V,hV,hvo,hvy⟩ := mem_nhds_iff.mp hk
  have hsm : ContDiffOn ℝ ∞ k V := fun _ hx => (hV hx).1.contDiffWithinAt
  obtain ⟨W,hwo,hwy,hwc,hwk⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hvo (singleton_subset_iff.mpr hvy)
  obtain ⟨a,ha,_,_,hea,_⟩ := smooth_restriction hwk hvo hwc hsm
  have hi : ∀ᶠ z in 𝓝 (c.ξ y), z ∈ frontier Ω → a z ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a z) = z := by
    filter_upwards [hwo.eventually_mem (singleton_subset_iff.mp hwy),hk] with z hz h
    rw [hea (subset_closure hz)]
    exact h.2
  have hd := arc_positive ht hy hρ ha hn he hi
  have hp : ∀ᶠ z in 𝓝 (c.ξ y), z ∈ frontier Ω →
      ρ z = 0 ∧ a z ∈ Ioo (0:ℝ) 5 ∧ c.ξ (a z) = z := by
    filter_upwards [hs.eventually_nhds,hi] with z hz h
    exact fun hw => ⟨Chart.defining_zero hρ.continuous hw hz,h hw⟩
  obtain ⟨p,hF,hx,hp'⟩ := patch_of_map (hρ.prodMk ha) hd hs hp
  exact ⟨p,hx,by rw [hF]; exact hp'⟩

end LocalizedBoundary.Green
