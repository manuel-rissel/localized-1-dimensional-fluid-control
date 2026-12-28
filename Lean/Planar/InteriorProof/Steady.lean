module

public import Planar.InteriorProof.Characteristics

/-! # Steady backgrounds with either sign of the group parameter -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Seed
variable {D : Set Plane} {dom : Domain Ω Γ}
  {w : X Ω} (u : tests dom D)

def steady (a : ℝ) : Motion Ω where
  q _ := (-a) • pack dom (Tests.scalarTest u)
  r _ := 0
  cont := continuous_const
  slope := continuous_const
  deriv t := hasDerivAt_const t _

def drive (a : ℝ) : Data Ω :=
  (a*a) • pack dom ⟨Tests.scalarB u u,Tests.advect u u,Tests.repB u u⟩

theorem drive_valid (a : ℝ) : drive u a ∈ valid dom :=
  (valid dom).smul_mem _ (pack_valid dom _)

theorem drive_available (h : Tests.B u u ∈ universal w) (a : ℝ) :
    reconstruction dom.curl_bijective (drive u a).1 ∈ universal w := by
  change reconstruction dom.curl_bijective ((a*a) • Tests.scalarB u u) ∈ _
  rw [map_smul,← Tests.curl_B,reconstruction_curl]
  exact (universal w).smul_mem _ h

theorem steady_available (h : u.val ∈ universal w) (a t : ℝ) :
    Available dom (universal w) (steady u a) t := by
  change reconstruction dom.curl_bijective ((-a) • curl Ω u.val) ∈ _
  rw [map_smul,reconstruction_curl]
  exact (universal w).smul_mem _ h

theorem advection_steady (p : TestSpace Ω) :
    ⇑(coupling dom p (curl Ω u.val)) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ (representative Ω p) x (Tests.field u x) := by
  filter_upwards [coupling_velocity dom p u.val, Tests.velocity_ae u] with x hx hv
  rw [hx,hv,Tests.field_eq]

theorem steady_euler (a : ℝ) : Euler dom (steady u a) (drive u a) 0 1 := by
  intro t _
  refine ⟨(valid dom).smul_mem _ (pack_valid dom _),?_⟩
  have h : coupling dom (Tests.scalarTest u) (curl Ω u.val) = Tests.scalarB u u :=
    Lp.ext ((advection_steady u _).trans (Tests.scalarB_ae _ _).symm)
  change (0 : Scalar Ω) = (a*a) • Tests.scalarB u u -
    ((-a) • coupling dom (Tests.scalarTest u)) ((-a) • curl Ω u.val)
  rw [smul_apply,map_smul,h,smul_smul,neg_mul_neg,sub_self]

theorem steady_velocity (a t : ℝ) :
    Velocity dom ((steady u a).q t) ((-a) • Tests.field u) := by
  change (fun x => vectorEquiv.symm (val Ω (reconstruction dom.curl_bijective
    ((-a) • curl Ω u.val)) x)) =ᵐ[volume.restrict Ω] _
  rw [map_smul,reconstruction_curl,map_smul]
  filter_upwards [Lp.coeFn_smul (-a) (val Ω u.val),Tests.velocity_ae u] with x hx hv
  rw [hx,Pi.smul_apply,map_smul,hv,Pi.smul_apply,Tests.field_eq]

theorem steady_rich (a : ℝ) : Rich dom (steady u a) 1 := by
  let p := (Transport.solution u).pull
  let Φ := fun s t : ℝ => p.g.Φ ((s-t)*(-a))
  have hf : Characteristics Ω 1 (fun _ => (-a) • Tests.field u) Φ := by
    constructor
    · intro s
      exact p.g.joint.comp
        (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk contDiff_snd)
    · intro t x
      simp only [Φ,sub_self,zero_mul,p.g.identity]
    · intro s r t x
      unfold Φ
      rw [← p.g.group,show (s-r)*(-a)+(r-t)*(-a) = (s-t)*(-a) by ring]
    · exact fun s t => p.maps _
    · intro t _ x hx
      have hd := ((hasDerivAt_id' t).sub_const t).mul_const (-a)
      rw [one_mul] at hd
      have hh := (p.g.curve x ((t-t)*(-a))).scomp t hd
      rw [sub_self,zero_mul,p.g.identity,p.g.agree _ (subset_closure hx)] at hh
      exact hh
  exact rich_of_characteristics hf (fun t _ => steady_velocity u a t)

def group (u : tests dom D) := (Transport.solution u).m.ev

/-- The generator on transported compact tests coincides with the two
terms of the linearization, with the sign fixed by the chosen clock. -/
theorem group_deriv (Q : Data Ω) (hq : Q ∈ valid dom) :
    HasDerivAt (fun t => (group u).U t Q.1)
      (linearized (pack dom (Tests.scalarTest u)) Q) 0 := by
  obtain ⟨q,rfl⟩ := hq
  have h := representative_represents q
  have hq' : q.val ∈ patchTests Ω Ω := ⟨_,h,h.2.2.1⟩
  have ht : (group u).transport q.val = coupling dom q (curl Ω u.val) := by
    apply Lp.ext
    exact ((Transport.solution u).transport _ hq' _ h).trans (advection_steady u q).symm
  have hc : (group u).correction q.val = coupling dom (Tests.scalarTest u) q.val := by
    apply Lp.ext
    refine ((Transport.solution u).correction q.val).trans ?_
    filter_upwards [coupling_ae dom (Tests.scalarTest u) q.val,
      ae_restrict_mem dom.isOpen.measurableSet] with x hx hx'
    have he : planarLap (Tests.stream u) =ᶠ[𝓝 x] Tests.ζ u := by
      filter_upwards [dom.isOpen.mem_nhds hx'] with y hy using Tests.laplacian u y hy
    rw [hx,he.fderiv_eq]
    rfl
  have hd := (group u).generator q.val hq'
  rw [ht,hc,add_comm] at hd
  exact hd

end Planar.Interior.Passage
