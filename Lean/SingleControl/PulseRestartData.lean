module
public import SingleControl.PulseRestartRate
public import SingleControl.ConeSubinterval
public import SingleControl.ConeAgreement

/-! # Smooth data on the physical clock -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.AppendixWall SingleControl.Mesh
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {v : H1 Ω} {s : Switched.Stream}
  {a b T K C : ℝ} {l : VelocityInterpolation Ω K} {D : Load Ω T}
  {F : ℝ → H Ω} {α : ℝ → ℝ} {g : ℝ → Plane → ℝ}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {x y : Scalar Ω} {n : ℕ}


/-- The load is evaluated by Green's identity on any smooth lift.
The speed bound may depend on the entire finite mesh. -/
structure Data (dom : Domain Ω Γ) (s : Switched.Stream) (v : H1 Ω)
    (T : ℝ) (F : ℝ → H Ω) (α : ℝ → ℝ) (g : ℝ → Plane → ℝ)
    (D : Load Ω T) (M : ℝ → Scalar Ω →L[ℝ] H Ω) : Prop where
  harmonic : curlJet Ω v.val = 0
  field : ⇑(v.val 0) =ᵐ[volume.restrict Ω] fun p => vector (Extension.field s.ψ p)
  force : MemLp F 2 (time T)
  continuous : Continuous α
  smooth : ContDiff ℝ ∞ (Function.uncurry g)
  velocity : Multiplies T (fun t => α t • v.val 0) M
  bounded : ∀ᵐ t ∂time T, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂volume.restrict Ω,
    ‖(α t • v.val 0 : H Ω) p‖ ≤ C
  loading : ∀ᵐ t ∂time T, ∀ w, D t w = ⟪val Ω w,F t⟫_ℝ + wallPair (wall dom smooth) t w

variable {z : ℝ → Scalar Ω} {R P : ℝ → H Ω} {u : ℝ → H1 Ω}
  {r : ℝ → X Ω}

def Sol (dom : Domain Ω Γ) (s : Switched.Stream) (a b : ℝ) (F : ℝ → H Ω)
    (α : ℝ → ℝ) (g : ℝ → Plane → ℝ) (x : Scalar Ω) (z : ℝ → Scalar Ω)
    (R : ℝ → H Ω) (u : ℝ → H1 Ω) :=
  Planar.WallData.Solution dom 1 (b-a) (fun t => F (a+t))
    (normalSignal dom s (fun t => α (a+t))) (fun t => g (a+t)) x z R u

theorem translate_ae {p : ℝ → Prop} (ha : 0 ≤ a) (hb : b ≤ T)
    (hp : ∀ᵐ t ∂time T, p t) : ∀ᵐ t ∂time (b-a), p (a+t) :=
  (EnergyVelocity.restart_measure a b).quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hp)

theorem Data.solve (d : Data dom s v T F α g D M)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (x : Scalar Ω) :
    ∃ z R u, Sol dom s a b F α g x z R u := by
  have hf : MemLp (fun t => F (a+t)) 2 (time (b-a)) :=
    (d.force.mono_measure (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl)
      ).comp_measurePreserving (EnergyVelocity.restart_measure a b)
  have hg : ContDiff ℝ ∞ (Function.uncurry (fun t => g (a+t))) :=
    d.smooth.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  obtain ⟨z,R,u,h,_⟩ := smooth_solution dom s
    (d.continuous.comp (continuous_const.add continuous_id)) hg (sub_pos.mpr hab) hf x
  exact ⟨z,R,u,h⟩

theorem Data.rate_ae (d : Data dom s v T F α g D M)
    (ha : 0 ≤ a) (hb : b ≤ T) (h : Sol dom s a b F α g x z R u)
    (l : VelocityInterpolation Ω K)
    (hp : ∀ᵐ t ∂time (b-a), ∀ᵐ p ∂volume.restrict Ω, P t p = z t p • (u t).val 0 p) :
    (fun t => rate l D M (fun r => reconstruction dom.curl_bijective (z (r-a))) (a+t))
      =ᵐ[time (b-a)] fun t => -testPair (val Ω)
        (turnField Ω (P t - R t + turnField Ω (F (a+t)))) := by
  unfold Sol at h
  filter_upwards [translate_ae ha hb d.loading, translate_ae ha hb d.bounded,
    translate_ae ha hb d.velocity,h.trace,hp,ae_restrict_mem measurableSet_Icc]
    with t hd hc hm ht hP hi
  obtain ⟨B,hB,hb'⟩ := hc
  have he := physical_velocity dom s d.field d.harmonic h hi
  rw [he] at hP
  have hx : ∀ᵐ p ∂volume.restrict Ω, P t p =
      z t p • (recover dom (z t) p + (α (a+t) • v.val 0 : H Ω) p) := by
    filter_upwards [hP,Lp.coeFn_add (recover dom (z t)) (α (a+t) • v.val 0)] with p h₁ h₂
    rw [h₁,h₂]; rfl
  have hg := (Planar.WallData.trace_iff dom (smooth_slice d.smooth (a+t))
    (show EqOn (g (a+t)) (g (a+t)) (frontier Ω) from fun _ _ => rfl) _ _).mp ht
  have hw := trace_pair (z := wall dom d.smooth) (t := a+t) dom hg
  refine rate_identity l D M _ _ (dom := dom) (by rw [add_sub_cancel_left]) hB hb' hx (hm _) ?_
  exact fun w => (hd w).trans (congrArg (_ + ·) (hw w).symm)

end SingleControl.PulseRestart
