module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.RotationPlane
public import FlowAnalysis.HydrodynamicError

/-!
# How the two rotations act on the three radial components

The outer field rotates the entire composite. A suitably placed copy of
the composite acts as a rigid rotation on the small vortex and vanishes
near the fixed medium vortex. These are local assertions for the actual
periodic fields, including the derivatives at support boundaries.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.RotationCores

open Set Filter FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalStress Periodization PeriodicVortices LargePeriodicStationarity
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open TranslatedInteractions Profiles RigidCore RotationPlane LocalCoreTransport
open scoped Topology

abbrev Plane := ℝ × ℝ

theorem triangle (p q r : Plane) : ‖E (p-r)‖ ≤ ‖E (p-q)‖ + ‖E (q-r)‖ := by
  rw [show p-r = (p-q)+(q-r) by abel, map_add]
  exact norm_add_le _ _

theorem triangle_zero (p q : Plane) : ‖E p‖ ≤ ‖E (p-q)‖ + ‖E q‖ := by
  simpa only [sub_zero] using triangle p q 0

theorem rev (p q : Plane) : ‖E (p-q)‖ = ‖E (q-p)‖ := by
  rw [map_sub,map_sub,norm_sub_rev]

theorem periodic_vanish {a R : ℝ} (ha : 0 < a) (hsmall : a < 1/10) (hR : R ≤ a)
    (c p : Plane) (hc : ‖E c‖ = a) (hp : ‖E p‖ < 2*a) (hd : R < ‖E (p-c)‖)
    (v : Plane → Plane) (hv : ∀ x, v x ≠ 0 → ‖E (x-c)‖ ≤ R) :
    periodizeVector 1 v =ᶠ[𝓝 p] fun _ => 0 := by
  have hvb : ∀ x, v x ≠ 0 → ‖x‖ ≤ 2*a := by
    intro x hx
    linarith [norm_E x, triangle_zero x c, hv x hx]
  have hcont : Continuous (fun x : Plane => ‖E x‖) := by fun_prop
  have hc' : Continuous (fun x : Plane => ‖E (x-c)‖) := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hp),
    hc'.continuousAt.eventually (lt_mem_nhds hd)] with x hx hx'
  change ‖E x‖ < 2*a at hx
  change R < ‖E (x-c)‖ at hx'
  have hzero : v x = 0 := by
    by_contra hn
    exact (not_le.mpr hx') (hv x hn)
  have hm : 2*a + ‖x‖ < 1 := by linarith [norm_E x]
  exact (Prod.ext
    (periodize_eq_of_support_margin zero_lt_one (fst_support_bound hvb) x hm)
    (periodize_eq_of_support_margin zero_lt_one (snd_support_bound hvb) x hm) :
    periodizeVector 1 v x = v x).trans hzero

theorem large_vanish {a s : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (hs : 0 < s) (hs' : 5*s ≤ a) (c p : Plane) (hc : ‖E c‖ = a)
    (hp : ‖E p‖ < 2*a) (hd : 5*s < ‖E (p-c)‖) :
    (large hs c : Plane → Plane) =ᶠ[𝓝 p] fun _ => 0 :=
  periodic_vanish ha hsmall hs' c p hc hp hd _ fun x hx =>
    large_E_support hs c x (subset_tsupport _ hx)

theorem seed_vanish {a R : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (hR : 0 < R) (hR' : R ≤ a) (c p : Plane) (hc : ‖E c‖ = a)
    (hp : ‖E p‖ < 2*a) (hd : R < ‖E (p-c)‖) :
    (centeredField hR c : Plane → Plane) =ᶠ[𝓝 p] fun _ => 0 :=
  periodic_vanish ha hsmall hR' c p hc hp hd _ fun x hx =>
    seed_E_support hR c x (subset_tsupport _ hx)

/-- The rotating background vanishes near an entire static medium vortex,
including near the edge of its support. -/
theorem composite_vanish {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (q b c : Plane) (hq : ‖E q‖ = a) (hb : ‖E b‖ = a) (hc : ‖E c‖ = a)
    (hsep : a/3 < ‖E (c-q)‖ ∧ a/3 < ‖E (c-(-q))‖ ∧ a/3 < ‖E (c-b)‖)
    (p : Plane) (hp : p ∈ tsupport (RadialCutoffs.largeV false (a/50) c.1 c.2)) :
    (composite (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity)
      q b : Plane → Plane) =ᶠ[𝓝 p] fun _ => 0 := by
  have h₀ := large_E_support (show 0 < a/50 by positivity) c p hp
  have h₁ : ‖E p‖ < 2*a := by linarith [triangle_zero p c]
  rw [rev] at h₀
  have h₂ := large_vanish ha hsmall (show 0 < a/50 by positivity)
    (by linarith) q p hq h₁ (by linarith [hsep.1,triangle c p q])
  have h₄ := seed_vanish ha hsmall (show 0 < a/1000 by positivity)
    (by linarith) b p hb h₁ (by linarith [hsep.2.2,triangle c p b])
  filter_upwards [h₂,h₄] with x hx hy
  simp only [composite,Submodule.coe_add,Pi.add_apply,hx,hy,add_zero]

/-- On the moving seed the medium vortex is rigid and the other seed vanishes. -/
theorem composite_rigid {a : ℝ} (ha : 0 < a) (hsmall : a < 1/10)
    (q b z d : Plane) (hq : ‖E q‖ = a) (hb : ‖E b‖ = a)
    (hqb : a/3 < ‖E (q-b)‖) (hqd : ‖E (q-d)‖ < a/50) (hzd : ‖E (z-d)‖ < a/50)
    (p : Plane) (hp : p ∈ tsupport (translate z (Cutoff.smallW (a/1000)))) :
    (composite (show 0 < a/50 by positivity) (show 0 < a/1000 by positivity)
      q b : Plane → Plane) =ᶠ[𝓝 p] rotationField q := by
  have h₀ := seed_E_support (show 0 < a/1000 by positivity) z p hp
  have h₁ : ‖E (p-q)‖ < a/20 := by
    rw [map_sub] at hqd hzd h₀ ⊢
    exact Geometry.rigid_core_margin ha hqd hzd h₀
  have h₂ : ‖E p‖ < 2*a := by linarith [triangle_zero p q]
  have h₃ := large_germ (show 0 < a/50 by positivity) (by linarith)
    q p (by linarith)
  rw [rev] at h₁
  have h₅ := seed_vanish ha hsmall (show 0 < a/1000 by positivity)
    (by linarith) b p hb h₂ (by linarith [triangle q p b])
  filter_upwards [h₃,h₅] with x hx hy
  simp only [composite,Submodule.coe_add,Pi.add_apply,hx,hy,add_zero]

end ControlFoundations.RotationCores
