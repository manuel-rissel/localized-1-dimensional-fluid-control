module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.WallCenters
public import Planar.InteriorProof.SeedLift
public import Planar.InteriorProof.PropSeed

/-!
# The three velocity summands of the bounded-domain profile

Normalize each radial primitive at its outer radius. All three streams,
including the smaller pair under a simultaneous rotation, are supported
in the physical domain. Reconstruction therefore gives the classical
circular velocity at the specified centre.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open FlowAnalysis.TestPrimitive FlowAnalysis.Cutoff
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {a b B : ℝ} {z : Plane}

def coreStream (b B : ℝ) :=
  primitive (B^2) (fun t => Profile.coreCut b B t / 2) ∘ Profile.sq

theorem core_smooth (hb : 0 < b) (hB : b < B) : ContDiff ℝ ∞ (coreStream b B) :=
  (primitive_contDiff ((Profile.smooth_core hb hB).div_const 2) _).comp Seed.sq_smooth

theorem core_field (hb : 0 < b) (hB : b < B) (x : Plane) :
    Extension.field (coreStream b B) x = Profile.spin (Profile.coreCut b B) x := by
  have hc := (Profile.smooth_core hb hB).div_const 2
  have hd := (primitive_contDiff hc (B^2)).differentiable (by simp)
  change (-(Moments.part (0,1) (coreStream b B) x),Moments.part (1,0) (coreStream b B) x) = _
  rw [coreStream,Seed.radial_part hd,Seed.radial_part hd,primitive_deriv hc.continuous]
  simp [Profile.spin]
  constructor <;> ring

theorem core_radius (b : ℝ) (hB : 0 < B) (x : Plane) (hx : x ∈ tsupport (coreStream b B)) :
    Profile.sq x ≤ B^2 := by
  apply closure_minimal (s := Function.support (coreStream b B))
    (t := {y | Profile.sq y ≤ B^2}) _ (isClosed_le Seed.sq_smooth.continuous continuous_const) hx
  intro y hy
  change Profile.sq y ≤ B^2
  apply le_of_not_gt
  intro he
  apply hy
  unfold coreStream Function.comp primitive
  calc
    _ = ∫ _t in B^2..Profile.sq y, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le he.le] at ht
      have hs := Real.sqrt_le_sqrt ht.1
      rw [Real.sqrt_sq hB.le] at hs
      simp [Profile.coreCut,ControlFoundations.RadialCutoffs.χ_zero hs]
    _ = 0 := by simp

theorem translated_field {k : Plane → ℝ} (hk : ContDiff ℝ ∞ k) (z x : Plane) :
    Extension.field (move k z) x = Extension.field k (x-z) := by
  have h : HasFDerivAt (move k z) _ x :=
    ((hk.differentiable (by simp) (x-z)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z))
  simp [Extension.field,h.fderiv]

theorem support_at_center {k : Plane → ℝ} {r : ℝ} {d : ℂ}
    (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω) (hr : 0 < r) (hd : r + ‖d‖ < 3*a)
    (hk : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2) :
    tsupport (move k (center z d)) ⊆ Ω := by
  intro x hx
  have ht := move_radius hr hk hx
  let e := Complex.equivRealProdCLM.symm
  have he : dist (e (center z d)) (e z) = ‖d‖ := by
    rw [dist_comm]
    unfold e
    rw [dist_center,sub_self,map_zero,zero_sub,norm_neg]
  apply hΩ
  rw [mem_disk (by positivity)]
  apply (dist_triangle (e x) (e (center z d)) (e z)).trans_lt
  rw [he]
  exact (add_le_add_left ht _).trans_lt hd

def large (dom : Domain Ω Γ) (a : ℝ) (z : Plane) : X Ω :=
  vortex dom (coreStream (2*a) (5*a/2)) z

def middle (dom : Domain Ω Γ) (a : ℝ) (z : Plane) : X Ω :=
  vortex dom (coreStream (a/20) (a/10)) z

def smaller (dom : Domain Ω Γ) (a : ℝ) (z : Plane) (u : ℂ) :=
  middle dom a (center z (u * a)) +
    vortex dom (Seed.stream (a/1000)) (center z (u * Centres.p a))

theorem core_ae (dom : Domain Ω Γ) (hb : 0 < b) (hB : b < B)
    (hs : tsupport (move (coreStream b B) z) ⊆ Ω) :
    ⇑(val Ω (vortex dom (coreStream b B) z)) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (Profile.coreCut b B) z := by
  have hc := compact_of_radius (hb.trans hB) (core_radius b (hb.trans hB))
  refine (vortex_ae dom (core_smooth hb hB) hc hs).trans (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,translated_field (core_smooth hb hB),core_field hb hB,
    Profile.atCentre,sub_eq_add_neg]

theorem large_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω) :
    ⇑(val Ω (large dom a z)) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (Profile.coreCut (2*a) (5*a/2)) z := by
  apply core_ae dom (by linarith) (by linarith)
  simpa only [center,map_zero,add_zero] using support_at_center (d := 0) ha hΩ
    (by positivity : 0 < 5*a/2) (by simp; linarith) (core_radius (2*a) (by positivity))

theorem middle_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {d : ℂ} (hd : ‖d‖ = a) :
    ⇑(val Ω (middle dom a (center z d))) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (Profile.coreCut (a/20) (a/10)) (center z d) := by
  apply core_ae dom (by linarith) (by linarith)
  exact support_at_center ha hΩ (by positivity : 0 < a/10) (by linarith)
    (core_radius (a/20) (by positivity))

theorem small_nearby_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {d : ℂ} (hd : a/1000 + ‖d‖ < 3*a) :
    ⇑(val Ω (vortex dom (Seed.stream (a/1000)) (center z d))) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (seedCoefficient (a/1000)) (center z d) := by
  have hr : 0 < a/1000 := by positivity
  have hs := support_at_center (k := Seed.stream (a/1000)) (d := d) ha hΩ hr hd
    (fun _ => Seed.stream_support)
  refine (vortex_ae dom (Seed.stream_smooth _) (Seed.stream_compact hr) hs).trans
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,translated_field (Seed.stream_smooth _),Seed.stream_field,
    Profile.atCentre,sub_eq_add_neg]

theorem small_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {d : ℂ} (hd : ‖d‖ = a) :
    ⇑(val Ω (vortex dom (Seed.stream (a/1000)) (center z d))) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (seedCoefficient (a/1000)) (center z d) :=
  small_nearby_ae dom ha hΩ (by linarith)

/-- The initial copy in a rotation about an admissible centre has its
classical velocity. Only the location of its centre is needed here. -/
theorem copies_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {d : ℂ} (hd : d ∈ Centres.permitted a) {F : ℂ → ℂ}
    (hr : ‖F (Centres.p a) - d‖ < 7 * (a/160)) :
    ⇑(val Ω (copies z a (vortex dom (Seed.stream (a/1000))) F)) =ᵐ[volume.restrict Ω]
      vectorEquiv ∘ Profile.atCentre (seedCoefficient (a/1000)) (center z (F (Centres.p a))) := by
  apply small_nearby_ae dom ha hΩ
  linarith [hd.1,norm_sub_norm_le (F (Centres.p a)) d]

theorem rotated_copy_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {d : ℂ} (hd : d ∈ Centres.permitted a) {F : ℂ → ℂ}
    (hr : ‖F (Centres.p a) - d‖ < 7 * (a/160)) {u : ℂ} (hu : ‖u‖ = 1) :
    ⇑(val Ω (copies z a (vortex dom (Seed.stream (a/1000))) (Rotations.turn d u ∘ F)))
      =ᵐ[volume.restrict Ω] vectorEquiv ∘ Profile.atCentre (seedCoefficient (a/1000))
        (center z (Rotations.turn d u (F (Centres.p a)))) :=
  copies_ae dom ha hΩ hd (F := Rotations.turn d u ∘ F)
    (by rw [Function.comp_apply,Rotations.turn_radius hu]; exact hr)

theorem smaller_ae (dom : Domain Ω Γ) (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ⇑(val Ω (smaller dom a z u)) =ᵐ[volume.restrict Ω] fun x =>
      vectorEquiv (Profile.atCentre (Profile.coreCut (a/20) (a/10)) (center z (u * a)) x +
        Profile.atCentre (seedCoefficient (a/1000)) (center z (u * Centres.p a)) x) := by
  have hM : ‖u * a‖ = a := by
    rw [norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hC : ‖u * Centres.p a‖ = a := by rw [norm_mul,hu,one_mul,Centres.radius ha]
  rw [smaller,map_add]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [middle_ae dom ha hΩ hM,small_ae dom ha hΩ hC] with x h₁ h₂
  rw [Pi.add_apply,h₁,h₂,map_add]
  rfl

theorem center_c (z : Plane) (a : ℝ) : center z (a : ℂ) = z + Profile.c a := rfl

theorem decomposition (dom : Domain Ω Γ) {w : X Ω} {a : ℝ} {z : Plane}
    (ha : 0 < a) (hΩ : disk z (3*a) ⊆ Ω)
    (hw : ⇑(val Ω w) =ᵐ[volume.restrict Ω] Profile.W a z) :
    large dom a z + middle dom a (z + Profile.c a) +
      vortex dom (Seed.stream (a/1000)) (z + Profile.p a) = w := by
  have he : large dom a z + smaller dom a z 1 = w := by
    apply val_injective dom.isOpen
    rw [map_add]
    apply Lp.ext
    refine (Lp.coeFn_add _ _).trans (EventuallyEq.trans ?_ hw.symm)
    filter_upwards [large_ae dom ha hΩ,smaller_ae dom ha hΩ (norm_one (α := ℂ))] with x h₁ h₂
    simp only [Pi.add_apply,h₁,h₂,one_mul,center_c,center_p,Profile.W,Function.comp_apply,
      Profile.raw,map_add]
  simpa only [smaller,one_mul,center_c,center_p,add_assoc] using he

end Planar.Interior.Shifts
