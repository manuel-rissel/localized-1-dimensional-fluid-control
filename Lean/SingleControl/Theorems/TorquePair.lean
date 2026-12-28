module
public import SingleControl.Theorems.TorqueMoments

/-! # A circular velocity with zero moment and unit viscous moment -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
local notation "μ" => volume.restrict Ω

/-- The first component is vorticity and the last component is its
Laplacian. The reconstructed velocity therefore has Laplacian V. -/
structure Circular (dom : Domain Ω Γ) (o : Plane) (U V : Data Ω) : Prop where
  first : Swirl dom o U
  second : Swirl dom o V
  next : U.2.2.2 = V.1
  mass : circulation (state dom U) = 1/4
  zero : circulation (state dom V) = 0
  initial : angular dom (view dom U) = 0
  unit : angular dom (view dom V) = 1

/-- The two fields have the actual smooth curls ζ and Δζ. -/
theorem circular_of_stream (dom : Domain Ω Γ) (hd : Ω = disk o R) (hr : 0 < R)
    {p : Plane → ℝ} (hp : Radial o p) (hz : ∀ x ∈ frontier Ω, p x = 0)
    (hi : tsupport (planarLap p) ⊆ Ω) (hm : (∫ x, planarLap p x) = 1/4)
    (he : coefficient Ω o R (planarLap p) = 0) :
    ∃ U V : Data Ω, Circular dom o U V ∧
      ⇑U.1 =ᵐ[μ] planarLap p ∧ ⇑V.1 =ᵐ[μ] planarLap (planarLap p) := by
  have hf := hp.laplacian
  have hj := (planarLap_support _).trans hi
  let U := datum dom hf.smooth hi
  let V := datum dom hf.laplacian.smooth hj
  have hu : ⇑U.1 =ᵐ[μ] planarLap p := datum_ae dom hf.smooth hi
  have hv : ⇑V.1 =ᵐ[μ] planarLap (planarLap p) := datum_ae dom hf.laplacian.smooth hj
  have hm' := lap_moments dom hf.smooth hi hv
  refine ⟨U,V,⟨swirl_of_field dom hp hz hi,swirl_of_field dom hf (wall_zero dom hi) hj,
    Lp.ext ((datum_lap dom hf.smooth hi).trans hv.symm),?_,hm'.1,
    (physical_moment dom hd hr hf.smooth hi hu).trans he,?_⟩,hu,hv⟩
  · rw [circulation,state,curl_reconstruction,integral_congr_ae hu]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hi h)))).trans hm
  rw [physical_moment dom hd hr hf.laplacian.smooth hj hv,
    coefficient_lap dom hf.smooth hi,hm]
  norm_num

/-- The construction includes the normalized radial test, its correction
and the physical velocity of the second field as J∇ζ. -/
theorem disk_fields (dom : Domain Ω Γ) (hd : Ω = disk o R) (hr : 0 < R) :
    ∃ f : Plane → ℝ, Radial o f ∧ tsupport f ⊆ Ω ∧ (∫ x in Ω, f x) = 1 ∧
      let ζ := corrected (coefficient Ω o R f) f
      ∃ U V : Data Ω, Circular dom o U V ∧
        ⇑U.1 =ᵐ[μ] ζ ∧ ⇑V.1 =ᵐ[μ] planarLap ζ ∧
        ⇑(val Ω (state dom V)) =ᵐ[μ] vectorEquiv ∘ Extension.field ζ := by
  obtain ⟨p,hp,hz,hi,hm⟩ := unit_mass dom (o := o) ⟨R,hr,hd⟩
  let f := planarLap p
  have hf := hp.laplacian
  let b := coefficient Ω o R f
  let ζ := corrected b f
  have he : planarLap (corrected b p) = ζ := corrected_lap hp b
  have hh : ∀ x ∈ frontier Ω, corrected b p x = 0 := by
    intro x hx
    simp [corrected,hz x hx,wall_zero dom hi x hx]
  have hs := corrected_support hi b
  have ⟨hm',ha⟩ := corrected_moments dom o R hf.smooth hi hm
  obtain ⟨U,V,hu,hU,hV⟩ := circular_of_stream dom hd hr (corrected_radial hp b) hh
    (he.symm ▸ hs) (by rw [he]; exact hm') (by rw [he]; exact ha)
  rw [he] at hU hV
  refine ⟨f,hf,hi,?_,U,V,hu,hU,hV,?_⟩
  · exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hi h)))).trans hm
  filter_upwards [laplace_reconstruction dom (corrected_radial hf b).smooth
    (wall_zero dom hs) hV] with x hx
  rw [Function.comp_apply,SmoothTrace.field_eq,ContinuousLinearEquiv.apply_symm_apply]
  exact hx

theorem circular (dom : Domain Ω Γ) (ho : diskAt Ω o) :
    ∃ U V : Data Ω, Circular dom o U V := by
  obtain ⟨R,hr,hd⟩ := ho
  obtain ⟨_,_,_,_,U,V,hc,_⟩ := disk_fields dom hd hr
  exact ⟨U,V,hc⟩

end SingleControl.Theorems.Torque
