module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Conservation

/-! # The exact two conserved quantities in Example 6.3 -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage
variable {dom : Domain Ω Γ} {Y P Q : Motion Ω} {s t a b S ε δ : ℝ}
  {v u z w : X Ω} {D V W : Data Ω} {E : Submodule ℝ (X Ω)}

open WallEvolution
local notation "μ" => volume.restrict Ω
variable {o : Plane} {R c r : ℝ} {p : Four}

open Shifts

theorem same_center (dom : Domain Ω Γ) {x : Plane} (ho : diskAt Ω o) (hx : diskAt Ω x) :
    x = o := by
  obtain ⟨R,_,hR⟩ := ho
  obtain ⟨r,_,hr⟩ := hx
  let p : Four := ⟨Profile.sq x - Profile.sq o,2*(o.1-x.1),2*(o.2-x.2),0⟩
  have hp (y : Plane) (hy : y ∈ frontier Ω) : p.eval y = r^2 - R^2 := by
    rw [← DiskControl.wall_radius hr hy,← DiskControl.wall_radius hR hy]
    simp [p,Four.eval,Profile.sq]
    ring
  have he : ∃ d, ∀ y, p.eval y = d := by
    rcases classify_wall_polynomial dom p hp with h | ⟨z,_,d,e,h⟩
    · exact h
    have h₀ := h 0
    have h₁ := h (1,0)
    have h₂ := h (-1,0)
    simp [p,Four.eval,Profile.sq] at h₀ h₁ h₂
    have hz : e = 0 := by linarith
    exact ⟨d,by simpa [hz] using h⟩
  obtain ⟨d,h⟩ := he
  have h₀ := h 0
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  simp [p,Four.eval] at h₀ h₁ h₂
  exact Prod.ext (by linarith) (by linarith)

/-- The autonomous paths in the trace argument are among the Euler
returns with stationary force and identical endpoints. -/
theorem constant_stable (hr : Returns.Stable (rule dom) E) :
    Returns.Stable (Transport.constantRule dom) E := by
  rintro _ _ _ _ ⟨O,u,a,rfl,rfl,rfl,rfl⟩ hu _ hb v hv
  have he := steady_euler u a
  have hd := drive_valid u a
  have hp := (he 0 (left_mem_Icc.mpr zero_le_one)).1
  have heq : (Passage.drive u a).1 = selfAdvection ((steady u a).q 0) :=
    (sub_eq_zero.mp (he 0 (left_mem_Icc.mpr zero_le_one)).2.symm)
  have hy : Driven dom (steady u a) (Passage.drive u a) 1 := stationary hp hd heq _
  have hi (t : ℝ) : state dom ((steady u a).q t) ∈ E := by
    change reconstruction dom.curl_bijective ((-a) • curl Ω u.val) ∈ _
    rw [map_smul,reconstruction_curl]
    exact E.smul_mem _ hu
  have hf : state dom (Passage.drive u a) ∈ E := by
    change reconstruction dom.curl_bijective ((a*a) • Tests.scalarB u u) ∈ _
    rw [map_smul,← Tests.curl_B,reconstruction_curl]
    exact E.smul_mem _ hb
  exact preserves hy zero_lt_one hr (hi _) (hi _) hf 0 (left_mem_Icc.mpr zero_le_one)
    v hv _ (steady_response u a v)

/-- The moment criterion for the curl range in its velocity dual form, for the generated space
itself and before the use of viscosity. -/
theorem moments_of_patch {H : Set (X Ω)} (hl : LocallySaturating dom H) :
    MomentForm (generated dom H) := by
  obtain ⟨z,r,hr,hi,h⟩ := hl
  have hc := Returns.closed (rule dom) H
  have he := constant_stable (Returns.stable (rule dom) H)
  have ho := disk_open z r
  have hn := disk_nonempty z hr
  have hsub := subset_closure.trans hi
  have hlocal := localCurls_of_convections dom ho (disk_preconnected z r) hn hsub hc
    (h.patch le_rfl)
  obtain ⟨G,hG⟩ := wallGeometry_disc dom
  obtain ⟨hh,⟨d⟩⟩ := Tests.classification ho hsub hn hlocal
    (Tests.traceRich dom ho hn hsub hG) hG.flux (Tests.allValues dom ho hsub hn)
    (constant_paths dom _).paths hc he
  exact moment_form_of_traces dom hh d

theorem mem_generated_iff (ho : diskAt Ω o) (hl : LocallySaturating dom {w})
    (h₀ : circulation w = 0) (hm : moment o w = 0) (v : X Ω) :
    v ∈ generated dom {w} ↔ circulation v = 0 ∧ moment o v = 0 := by
  constructor
  · intro h
    obtain ⟨R,_,hR⟩ := ho
    rw [← mass_identity dom,← inertia_identity dom]
    exact ⟨generated_zero (fun x _ => mass_eq x) ((mass_identity dom w).trans h₀) h,
      generated_zero (angular_wall hR) ((inertia_identity dom o w).trans hm) h⟩
  · rintro ⟨hc,hv⟩
    apply (FlowAnalysis.Separation.mem_iff_all_annihilators_vanish _
      (Returns.closed (rule dom) {w}) v).mpr
    intro f hf
    rcases moments_of_patch hl f hf with ⟨d,he⟩ | ⟨x,hx,d,e,he⟩
    · rw [he,hc,mul_zero]
    · rw [he,same_center dom ho hx,hc,hv,mul_zero,mul_zero,add_zero]

end Planar.Interior.AngularExample
