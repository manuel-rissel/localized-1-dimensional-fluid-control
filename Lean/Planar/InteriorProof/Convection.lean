module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Fields
public import Planar.InteriorProof.PropPatch

/-!
# The vorticity interaction on the patch

Construct the bilinear convection from (4.4) by inverse curl. Its curl
is smooth and cannot enlarge the support of the differentiated argument.
Consequently the four scalar tests suffice for localization.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology

variable {Ω Γ D : Set Plane} {dom : Domain Ω Γ} {E : Submodule ℝ (X Ω)}

theorem tests_le_iff (dom : Domain Ω Γ) :
    tests dom D ≤ E ↔ LocalCurls E D := by
  constructor
  · intro h f hf hm
    let v := reconstruction dom.curl_bijective f
    have hv : curl Ω v = f := curl_reconstruction _ _
    refine ⟨v,h ((tests_iff dom v).mpr ⟨hv.symm ▸ hf,(moments_iff dom v).mpr ?_⟩),hv⟩
    intro p
    rw [pairing,hv]
    exact hm p
  · intro h v hv
    obtain ⟨hD,hM⟩ := (tests_iff dom v).mp hv
    obtain ⟨w,hw,he⟩ := h _ hD ((moments_iff dom v).mp hM)
    exact dom.curl_bijective.1 he ▸ hw

namespace Tests
variable (u v w : tests dom D)

def field := Extension.field (stream u)

theorem field_smooth : ContDiff ℝ ∞ (field u) := Extension.field_smooth (smooth u)

theorem field_eq (x : Plane) : field u x = vectorEquiv.symm (velocity u x) := by
  simp [field,Extension.field,vectorEquiv_symm_apply,velocity]

theorem field_add : EqOn (field (u + v)) (field u + field v) (closure Ω) := by
  intro x hx
  rw [field_eq,velocity_add u v hx,Pi.add_apply,map_add,Pi.add_apply,field_eq,field_eq]

theorem field_smul (a : ℝ) : EqOn (field (a • u)) (a • field u) (closure Ω) := by
  intro x hx
  rw [field_eq,velocity_smul u a hx,Pi.smul_apply,map_smul,Pi.smul_apply,field_eq]

def advect (x : Plane) : ℝ := fderiv ℝ (ζ v) x (field u x)

theorem advect_smooth : ContDiff ℝ ∞ (advect u v) :=
  ((represents v).1.fderiv_right (m := ∞) (by simp)).clm_apply (field_smooth u)

theorem advect_support : tsupport (advect u v) ⊆ tsupport (ζ v) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro h
  exact hx (by change fderiv ℝ (ζ v) x (field u x) = 0; rw [h]; rfl)

theorem advect_compact : HasCompactSupport (advect u v) :=
  (represents v).2.1.of_isClosed_subset (isClosed_tsupport _) (advect_support u v)

theorem advect_L2 : MemLp (advect u v) 2 (volume.restrict Ω) :=
  (advect_smooth u v).continuous.memLp_of_hasCompactSupport (advect_compact u v)

def scalarB : Scalar Ω := (advect_L2 u v).toLp (advect u v)

theorem repB : Represents (scalarB u v) (advect u v) :=
  ⟨advect_smooth u v,advect_compact u v,(advect_support u v).trans (represents v).2.2.1,
    (advect_L2 u v).coeFn_toLp.symm⟩

theorem scalarB_ae : ⇑(scalarB u v) =ᵐ[volume.restrict Ω] advect u v :=
  (repB u v).2.2.2.symm

def vorticityB : tests dom D →ₗ[ℝ] tests dom D →ₗ[ℝ] Scalar Ω := by
  refine LinearMap.mk₂ ℝ scalarB ?_ ?_ ?_ ?_
  · intro f g h
    apply Lp.ext
    filter_upwards [scalarB_ae (f+g) h, ((repB f h).add (repB g h)).2.2.2,
      ae_restrict_mem dom.isOpen.measurableSet] with x he hx hΩ
    rw [he,← hx,Pi.add_apply,advect,field_add f g (subset_closure hΩ),Pi.add_apply,map_add]
    rfl
  · intro a f g
    apply Lp.ext
    filter_upwards [scalarB_ae (a • f) g, ((repB f g).smul a).2.2.2,
      ae_restrict_mem dom.isOpen.measurableSet] with x he hx hΩ
    rw [he,← hx,Pi.smul_apply,advect,field_smul f a (subset_closure hΩ),Pi.smul_apply,map_smul]
    rfl
  · intro f g h
    apply Lp.ext
    filter_upwards [scalarB_ae f (g+h), ((repB f g).add (repB f h)).2.2.2] with x he hx
    rw [he,← hx,Pi.add_apply,advect,map_add,fderiv_add ((represents g).1.differentiable
      (by simp) x) ((represents h).1.differentiable (by simp) x)]
    rfl
  · intro a f g
    apply Lp.ext
    filter_upwards [scalarB_ae f (a • g), ((repB f g).smul a).2.2.2] with x he hx
    rw [he,← hx,Pi.smul_apply,advect,map_smul,
      fderiv_const_smul ((represents g).1.differentiable (by simp) x)]
    rfl

/-- The inverse-curl polarization of convection on smooth local tests. -/
def B : tests dom D →ₗ[ℝ] tests dom D →ₗ[ℝ] X Ω :=
  vorticityB.compr₂ (reconstruction dom.curl_bijective).toLinearEquiv.toLinearMap

theorem curl_B : curl Ω (B u v) = scalarB u v := by
  change curl Ω (reconstruction dom.curl_bijective (scalarB u v)) = _
  exact curl_reconstruction _ _

theorem curl_B_ae : ⇑(curl Ω (B u v)) =ᵐ[volume.restrict Ω] advect u v := by
  rw [curl_B]
  exact scalarB_ae _ _

theorem localize : B u v ∈ tests dom D ↔ ∀ p, pairing p (B u v) = 0 := by
  rw [tests_iff,moments_iff,and_iff_right_iff_imp]
  intro _
  rw [curl_B]
  exact ⟨advect u v,repB u v,(advect_support u v).trans (support v)⟩

end Tests
end Planar.Interior
