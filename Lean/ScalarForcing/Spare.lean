module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedRegion
public import ScalarForcing.SpareMotion
public import ScalarForcing.Orbit

/-!
# Rotations with one common auxiliary configuration

The fields transported by the inner rotations are differences of two
composites.  Their common subtracted configuration is fixed at angular
offset π/6.  The negative Laplacian interactions also vanish for the
transporting difference.  The moving seed reaches every point of the
small ball by two explicit turns.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open CoreTransportSobolev PhysicalQuadratic PhysicalTranslatedInteractions
open RotationEquations RotationDistances RotationPlane
open CircularReduction (center anchor)
open RadialKernel LocalInteraction
open Profiles (composite_solenoidal composite_mean_zero)
open ForcedGeometry (Rules)

attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1100000
variable {m : ℕ} {A : Submodule ℝ (Sobolev (m:ℝ))} {a : ℝ}

namespace Spare

/-- Distance from the arc midpoint to the other rotating background. -/
theorem offset {t β : ℝ} (ha : 0 < a)
    (hq : ‖E (anchor a β - center a t)‖ < a/50) :
    AngularGap (β - (t + Real.pi/6)) := by
  unfold AngularGap
  have he : E (Profiles.seedCenter a) =
      (Circle.exp (Real.pi/3) : ℂ) * E (Profiles.anchor a) := by
    have hρ : (Circle.exp (Real.pi/3) : ℂ) = ⟨1/2,Real.sqrt 3/2⟩ := by
      apply Complex.ext <;> simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,Real.cos_pi_div_three,Real.sin_pi_div_three]
    rw [hρ]
    apply Complex.ext <;> simp [E, Profiles.seedCenter, Profiles.anchor,
      Complex.mul_re, Complex.mul_im] <;> ring
  have heq : E (anchor a β - center a t) =
      ((Circle.exp (β-(t+Real.pi/6)) : ℂ) - (Circle.exp (Real.pi/6) : ℂ)) *
        (Circle.exp (t+Real.pi/6) : ℂ) * E (Profiles.anchor a) := by
    rw [map_sub, anchor, CircularReduction.center, E_rotation, E_rotation, he, sub_mul]
    have h₁ := Circle.exp_add (β-(t+Real.pi/6)) (t+Real.pi/6)
    rw [sub_add_cancel] at h₁
    have h₂ : Circle.exp (Real.pi/6) * Circle.exp (t+Real.pi/6) =
        Circle.exp t * Circle.exp (Real.pi/3) := by
      rw [← Circle.exp_add, ← Circle.exp_add]
      congr 1
      ring
    simp only [← Circle.coe_mul, ← h₁, h₂]
    simp only [Circle.coe_mul]
    ring
  have h0 := norm_anchor ha 0
  rw [CircularReduction.anchor_zero] at h0
  rw [heq, norm_mul, norm_mul, Circle.norm_coe, mul_one, h0] at hq
  exact (mul_lt_mul_iff_left₀ ha).mp (by linarith)

/-- Stationarity persists when the small centre is moved inside the orbit tube. -/
theorem moving_stationary (ha : 0 < a) (hs : a < 1/10)
    (t : ℝ) (z : ℝ × ℝ) (hz : ‖E (z-center a t)‖ < a/50) (n : ℕ) :
    quadratic n (moving ha (anchor a t) z) = 0 := by
  obtain ⟨_,_,h⟩ := separated_bg ha t (center a t) (norm_center ha t)
    (by simp only [sub_self,map_zero,norm_zero]; positivity)
  have hc := norm_anchor ha t
  have hd := norm_center ha t
  have hz' : ‖z‖ ≤ 3*a/2 := by linarith [norm_E z, RotationCores.triangle_zero z (center a t)]
  have hd' (x : ℝ × ℝ) (hx : x ∈ ({anchor a t,-anchor a t} : Set (ℝ × ℝ))) :
      5*(a/50)+a/1000 < ‖x-z‖ := by
    have hrev := RotationCores.rev z (center a t)
    linarith [(h x hx).1,RotationCores.triangle x z (center a t),Geometry.complex_norm_le_two (x-z)]
  have hcc : ‖E (anchor a t - -anchor a t)‖ = 2*a := by
    rw [map_sub,map_neg,sub_neg_eq_add,← two_smul ℝ,norm_smul,hc]
    norm_num
  apply Stationarity.composite_stationary_of_separated n (B := 2*a)
    (show 0<a/50 by positivity) (show 0<a/1000 by positivity) (anchor a t) z
  · linarith
  · linarith
  · linarith
  · linarith [norm_E (anchor a t)]
  · linarith
  · linarith [Geometry.complex_norm_le_two (anchor a t - -anchor a t)]
  · exact hd' _ (by simp)
  · exact hd' _ (by simp)

/-- Vanishing of the viscous correction is preserved under subtraction
of two configurations having no cross interactions. -/
theorem kernel_sub (n : ℕ) (Y C : SmoothField)
    (hY : mixedA n Y Y = 0) (hC : mixedA n C C = 0)
    (h : mixedA n Y C = 0 ∧ mixedA n C Y = 0) :
    mixedA n (Y-C) (Y-C) = 0 := by
  have he : Y-C = Y + (-1:ℝ) • C := by rw [show (-1:ℝ) • C = -C from neg_one_smul ℝ C,sub_eq_add_neg]
  rw [he]
  simp only [mixedA_add_left,mixedA_add_right,mixedA_smul_left,mixedA_smul_right,
    hY,hC,h.1,h.2,smul_zero,add_zero]

theorem stationary_sub (n : ℕ) (Y C : SmoothField) (hY : quadratic n Y = 0)
    (hC : quadratic n C = 0) (h : mixed n Y C = 0) : quadratic n (Y-C) = 0 := by
  change interaction n Y C = 0 at h
  rw [quadratic_sub,hY,hC,h,sub_self,add_zero]

/-- Both the transported and transporting fields lose the same fixed
configuration. Polarization on their difference identifies the mixed term. -/
theorem solves_sub (Y C : SmoothField) (W : ℝ → SmoothField) (κ : ℝ)
    (hY : ∀ n, quadratic n Y = 0)
    (hY' : ∀ n, quadratic n (Y-C) = 0)
    (hW : ∀ n s, quadratic n (W s) = 0)
    (hW' : ∀ n s, quadratic n (W s-C) = 0)
    (he : Solves (κ • Y) W) :
    Solves (κ • (Y-C)) (fun s => W s-C) := by
  intro n s
  have eq : mixed n (Y-C) (W s-C) = mixed n Y (W s) :=
    interaction_eq_of_equal_difference n _ _ _ _ (hY' n) (hW' n s)
      (hY n) (hW n s) (by abel)
  have hscale (u v : SmoothField) : mixed n (κ • u) v = κ • mixed n u v :=
    MixedLinearity.projectedMixed_smul_left n u v (smooth _) (smooth _) (periodic _) (periodic _) κ
  simp only [map_sub,hscale,eq]
  simpa only [hscale] using (he n s).sub_const (realize n C)

/-- The first auxiliary center coincides with the initial seed center. -/
theorem anchor_third (a : ℝ) : anchor a (Real.pi/3) = center a 0 := by
  have he : E (Profiles.seedCenter a) =
      (Circle.exp (Real.pi/3) : ℂ) * E (Profiles.anchor a) := by
    have hρ : (Circle.exp (Real.pi/3) : ℂ) = ⟨1/2,Real.sqrt 3/2⟩ := by
      apply Complex.ext <;> simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,Real.cos_pi_div_three,Real.sin_pi_div_three]
    rw [hρ]
    apply Complex.ext <;> simp [E, Profiles.seedCenter, Profiles.anchor,
      Complex.mul_re, Complex.mul_im] <;> ring
  apply E.injective
  rw [CircularReduction.center_zero,anchor,E_rotation,he]

/-- The second auxiliary center is obtained by a fixed turn of 1/100. -/
theorem perturbed (a : ℝ) :
    E (anchor a (Real.pi/3 + 1/100)) = (Circle.exp (1/100) : ℂ) * E (center a 0) := by
  rw [← anchor_third a,anchor,anchor,E_rotation,E_rotation,Circle.exp_add,Circle.coe_mul]
  ring

/-- The first rotation sets the radius. The second sets the angle.
Both centers are fixed before choosing the target z. -/
theorem two_turns (ha : 0<a) (Av : (ℝ × ℝ) → Prop)
    (hOuter : Av (center a 0))
    (hInner : ∀ q z κ, (q = anchor a (Real.pi/3) ∨ q = anchor a (Real.pi/3 + 1/100)) →
      ‖E q‖ = a → ‖E (q-center a 0)‖ < a/50 →
      (∀ s, ‖E (orbit q z κ s - center a 0)‖ < a/50) →
      Av z → Av (orbit q z κ 1))
    (z : ℝ × ℝ) (hz : ‖E (z-center a 0)‖ < a/100) : Av z := by
  let p := center a 0
  let q := anchor a (Real.pi/3 + 1/100)
  have hc : a/100 < 2 * ‖E q-E p‖ ∧ 2 * ‖E q-E p‖ < a/50 :=
    fixed_chord ha (norm_center ha 0) (perturbed a)
  obtain ⟨κ,_,hk⟩ := select_radius (q := E q) (p := E p)
    (norm_nonneg (E (z-p))) (hz.trans hc.1).le
  let w := orbit q p κ 1
  have hw : ‖E w-E p‖ = ‖E (z-p)‖ := by
    unfold w
    rw [E_orbit,mul_one]
    exact hk
  have hfirst : Av w := by
    refine hInner q p κ (.inr rfl) (norm_anchor ha _) ?_ ?_ hOuter
    · change ‖E (q-p)‖ < a/50
      rw [map_sub]
      linarith [hc.2]
    · intro s
      rw [map_sub,E_orbit]
      exact (Geometry.norm_turn_sub_start _ _ _).trans_lt hc.2
  obtain ⟨u,hu⟩ := Geometry.exists_turn (q := E p) (z := E w) (w := E z)
    (by rw [hw,map_sub])
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective u
  have hfinal : orbit p w θ 1 = z := by
    apply E.injective
    rw [E_orbit,mul_one,hθ,hu]
  rw [← hfinal]
  refine hInner p w θ (.inl (anchor_third a).symm) (norm_center ha 0) ?_ ?_ hfirst
  · simp only [p,sub_self,map_zero,norm_zero]
    positivity
  · intro s
    change ‖E (orbit p w θ s - p)‖ < a/50
    rw [map_sub,E_orbit,Geometry.norm_turn_sub,hw]
    exact hz.trans (by linarith)

abbrev F (ha : 0<a) (t : ℝ) := moving ha (anchor a t) (center a t)

/-- Auxiliary configuration held fixed at offset π/6. -/
abbrev aux (ha : 0<a) (t : ℝ) := F ha (t+Real.pi/6)

/-- Uniform separation survives the displacement of the seed, including
all intermediate points, not just the two endpoints. -/
private theorem moved_cross (ha : 0<a) (hs : a < 1/10)
    (t : ℝ) (z : ℝ × ℝ) (hz : ‖E (z-center a t)‖ < a/50) (n : ℕ) :
    mixed n (moving ha (anchor a t) z) (aux ha t) = 0 := by
  have hgap : AngularGap (Real.pi/6) := by norm_num [AngularGap]
  have hb : ‖z‖ ≤ 3*a/2 := by
    linarith [norm_E z, RotationCores.triangle_zero z (center a t),norm_center ha t]
  have hc (s : ℝ) : ‖anchor a s‖ ≤ 3*a/2 := by
    linarith [norm_E (anchor a s),norm_anchor ha s]
  have hd (s : ℝ) : ‖center a s‖ ≤ 3*a/2 := by
    linarith [norm_E (center a s),norm_center ha s]
  refine (cross_composites n ha hs (anchor a t) z (anchor a (t+Real.pi/6)) (center a (t+Real.pi/6))
    (hc _) hb (hc _) (hd _) ?_).1
  intro x hx y hy
  have gap := fun x hx => gap_separates ha t _ hgap x hx y hy
  have hm := Geometry.complex_norm_le_two (x-y)
  by_cases h : x ∈ cluster a t
  · linarith [gap x h]
  · have hzx : x = z := by
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      exact hx.resolve_left (fun e => h (by simp [cluster,e]))
    subst x
    have hd' := gap (center a t) (by simp [cluster])
    rw [RotationCores.rev] at hz
    linarith [RotationCores.triangle (center a t) z y]

/-- The transporting background can rotate about any point q selected
by the two-turn construction while remaining separated from the spare. -/
private theorem background_cross (ha : 0<a) (hs : a < 1/10)
    (t β : ℝ) (hq : ‖E (anchor a β-center a t)‖ < a/50) (n : ℕ) :
    mixed n (F ha β) (aux ha t) = 0 ∧
    mixedA n (F ha β) (aux ha t) = 0 ∧ mixedA n (aux ha t) (F ha β) = 0 := by
  have hc (s : ℝ) : ‖anchor a s‖ ≤ 3*a/2 := by
    linarith [norm_E (anchor a s),norm_anchor ha s]
  have hd (s : ℝ) : ‖center a s‖ ≤ 3*a/2 := by
    linarith [norm_E (center a s),norm_center ha s]
  refine cross_composites n ha hs _ _ _ _ (hc _) (hd _) (hc _) (hd _) ?_
  intro x hx y hy
  have hgap := gap_separates ha (t+Real.pi/6) _ (offset ha hq) y hy x
  rw [add_sub_cancel,RotationCores.rev] at hgap
  linarith [hgap hx, Geometry.complex_norm_le_two (x-y)]

/-- One inner turn for the difference of configurations. -/
private theorem turn (H : Rules A) (ha : 0<a) (hs : a<1/10)
    (t : ℝ) (q z : ℝ × ℝ) (κ : ℝ)
    (haux : ∀ β : ℝ, anchor a β = q → realize m (F ha β - aux ha t) ∈ A)
    (hq : ‖E q‖=a)
    (hqd : ‖E (q-center a t)‖ < a/50)
    (hw : ∀ s, ‖E (orbit q z κ s - center a t)‖ < a/50)
    (hstart : realize m (moving ha (anchor a t) z - aux ha t) ∈ A) :
    realize m (moving ha (anchor a t) (orbit q z κ 1) - aux ha t) ∈ A := by
  obtain ⟨β,hβ,hsep⟩ := separated_bg ha t q hq hqd
  have hbav := haux β hβ
  subst q
  let W : ℝ → SmoothField := fun s => moving ha (anchor a t) (orbit (anchor a β) z κ s)
  let C := aux ha t
  let Y := F ha β
  have hb := background_cross ha hs t β hqd
  have hY (n : ℕ) : quadratic n Y = 0 := rotated_stationary n ha hs β
  have hC (n : ℕ) : quadratic n C = 0 := rotated_stationary n ha hs _
  have hY' (n : ℕ) : quadratic n (Y-C) = 0 :=
    stationary_sub n _ _ (hY n) (hC n) (hb n).1
  have hk (n : ℕ) : mixedA n (Y-C) (Y-C) = 0 :=
    kernel_sub n _ _ (rotated_kernel n ha hs β) (rotated_kernel n ha hs _) (hb n).2
  have hW (n : ℕ) (s : ℝ) : quadratic n (W s) = 0 :=
    moving_stationary ha hs t _ (hw s) n
  have hW' (n : ℕ) (s : ℝ) : quadratic n (W s-C) = 0 :=
    stationary_sub n _ _ (hW n s) (hC n) (moved_cross ha hs t _ (hw s) n)
  have he : Solves (κ • Y) W := RotationEquations.inner ha hs (anchor a β) (center a β)
    (anchor a t) z (center a t) κ hq (norm_center ha β) (norm_anchor ha t)
    (anchor_center_dist ha β) hsep hqd hw
  have he' := solves_sub Y C W κ hY hY' hW hW' he
  have hsol : Y-C ∈ solenoidalFields :=
    solenoidalFields.sub_mem (composite_solenoidal _ _ _ _) (composite_solenoidal _ _ _ _)
  have hinit : realize m (W 0-C) ∈ A := by
    simp only [W,orbit_zero]
    exact hstart
  have hmean : PhysicalMean.physicalMean (W 1-C : SmoothField) = 0 := by
    have hw0 : PhysicalMean.physicalMean (W 1) = 0 := composite_mean_zero _ _ _ _
    have hc0 : PhysicalMean.physicalMean C = 0 := composite_mean_zero _ _ _ _
    exact (PhysicalMean.physicalMean_sub _ _ (smooth (W 1)).continuous
      (smooth C).continuous).trans (by rw [hw0,hc0,sub_self])
  apply H.transport (κ • (Y-C)) (fun s => W s-C)
    (solenoidalFields.smul_mem κ hsol)
    (fun n => TwoPulse.scaled_stationary κ (Y-C) n (hY' n))
    (fun n => TwoPulse.scaled_kernel κ (Y-C) n (hk n)) _ hinit
    (fun _ _ => solenoidalFields.sub_mem (composite_solenoidal _ _ _ _)
      (composite_solenoidal _ _ _ _)) (fun n s _ => he' n s) hmean
  rw [map_smul]
  exact A.smul_mem κ hbav

theorem translate_centered {R : ℝ} (hR : 0 < R) (p z : ℝ × ℝ) :
    PhysicalTranslation.translate p (centeredField hR z) = centeredField hR (p+z) := by
  apply Subtype.ext
  funext x
  change TranslatedInteractions.centeredVortex 1 R z (x-p) =
    TranslatedInteractions.centeredVortex 1 R (p+z) x
  rw [TranslatedInteractions.centeredVortex_eq_translate,
    TranslatedInteractions.centeredVortex_eq_translate]
  unfold TranslatedInteractions.translate
  rw [sub_sub]

/-- The background M at the initial anchor minus the common configuration
at π/6 stays fixed during both turns. We recenter the resulting disk. -/
theorem motion (H : Rules A) (ha : 0<a) (hs : a<1/10)
    (hstart : realize m (F ha 0 - aux ha 0) ∈ A)
    (hp : realize m (F ha (Real.pi/3) - aux ha 0) ∈ A)
    (hq : realize m (F ha (Real.pi/3 + 1/100) - aux ha 0) ∈ A) :
    SpareMotion (ForcedGeometry.pull (center a 0) A) ha := by
  let p := center a 0
  let B := Profiles.large (show 0<a/50 by positivity) (anchor a 0)
  let w : ℝ × ℝ → SmoothField := fun y => moving ha (anchor a 0) y - aux ha 0
  have step (γ β : ℝ) (hγ : realize m (F ha γ - aux ha 0) ∈ A)
      (he : anchor a β = anchor a γ) : realize m (F ha β - aux ha 0) ∈ A := by
    have hF : F ha β = F ha γ := by
      unfold F
      rw [center_eq_of_anchor_eq he,he]
    rwa [hF]
  refine ⟨PhysicalTranslation.translate (-p) (B - aux ha 0),?_⟩
  intro z hz
  have hu : ‖E (p+z-center a 0)‖ < a/100 := by
    change ‖E (p+z-p)‖ < a/100
    rwa [add_sub_cancel_left]
  have hav : realize m (w (p+z)) ∈ A := by
    apply two_turns ha (fun y => realize m (w y) ∈ A) hstart _ (p+z) hu
    intro q y κ hchoice
    refine turn H ha hs 0 q y κ ?_
    intro β he
    rcases hchoice with he' | he'
    · exact step _ _ hp (he.trans he')
    · exact step _ _ hq (he.trans he')
  have hd : ‖E (p+z-center a 0)‖ < a/50 := hu.trans (by linarith)
  have hstat : quadratic m (w (p+z)) = 0 :=
    stationary_sub m _ _ (moving_stationary ha hs 0 _ hd m) (rotated_stationary m ha hs _)
      (moved_cross ha hs 0 _ hd m)
  have hsol : w (p+z) ∈ solenoidalFields :=
    solenoidalFields.sub_mem (composite_solenoidal _ _ _ _) (composite_solenoidal _ _ _ _)
  have hw : w (p+z) = (B - aux ha 0) + centeredField (show 0<a/1000 by positivity) (p+z) := by
    change B + centeredField (show 0<a/1000 by positivity) (p+z) - aux ha 0 = _
    abel
  have he : PhysicalTranslation.translate (-p) (w (p+z)) =
      PhysicalTranslation.translate (-p) (B - aux ha 0) +
        centeredField (show 0<a/1000 by positivity) z := by
    rw [hw,map_add,translate_centered,neg_add_cancel_left]
  dsimp only
  rw [← he]
  refine ⟨ForcedGeometry.translated_solenoidal (-p) hsol,?_,?_⟩
  · unfold quadratic at hstat ⊢
    rw [← PhysicalTranslatedControl.operator_selfConvection,hstat,map_zero]
  · rw [ForcedGeometry.mem_pull,PhysicalTranslation.translate_neg_right]
    exact hav

end Spare

/-- Only three differences are needed. Their four underlying phases
come from two rounds of insertion on the outer Euler orbit. -/
theorem spare_motion (H : Rules A) (ha : 0 < a) (hs : a < 1/10)
    (h0 : realize m (rotW ha 0) ∈ A) (hi : Inserts A ha) :
    SpareMotion (ForcedGeometry.pull (center a 0) A) ha := by
  obtain ⟨hstart,hp,hq⟩ := two_rounds ha hs h0 hi
  apply Spare.motion H ha hs
  · rw [Spare.aux,zero_add]
    exact hstart
  · rw [Spare.aux,zero_add]
    exact hp
  · rw [Spare.aux,zero_add]
    exact hq

end ControlFoundations.ScalarForcing
