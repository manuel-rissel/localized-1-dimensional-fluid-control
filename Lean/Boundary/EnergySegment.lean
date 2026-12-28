module

public import Boundary.ShiftMomentum
public import Boundary.IntervalForce

/-!
# From an energy velocity to a final free interval

At each positive elapsed time the vorticity data are attached to an
H¹ representative of the continuous velocity. Almost everywhere this
representative must be the energy jet, by uniqueness of its weak
derivatives. The integrability and momentum equation then transfer to it.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

namespace LocalizedBoundary.EnergyVelocity
open Spatial MeasureTheory Set Filter

variable {Ω Γ : Set Plane} {ν T d : ℝ} {z : X Ω} {F : ℝ → H Ω}
  (a : EnergyVelocity Ω ν d (val Ω z) (fun t => F (T-d+t)))

/-- The vorticity regularity used on the final interval,
expressed in physical time. The velocity representative only has
to agree pointwise after the initial instant. -/
def CurlRegular (c : Chart Ω Γ) : Prop :=
  ∃ (u : ℝ → H1 Ω) (ω : ℝ → Scalar Ω) (Dω : Fin 2 → ℝ → Scalar Ω),
    (∀ t ∈ Ioc (T-d) T, (u t).val 0 = a.U (t-(T-d))) ∧
    (∀ t ∈ Ioc (T-d) T, IsCurl (u t) (ω t)) ∧
    ω (T-d) = curl Ω z ∧ ContinuousOn ω (Icc (T-d) T) ∧
    (∀ i, MemLp (Dω i) 2 (volume.restrict (Ioo (T-d) T))) ∧
    ∀ᵐ t ∂volume.restrict (Ioo (T-d) T), VorticityTrace c 0 (ω t) (fun i => Dω i t)

omit spatialPair in
private theorem shift_measure (T d : ℝ) :
    MeasurePreserving (fun t => t-(T-d))
      (volume.restrict (Ioo (T-d) T)) (volume.restrict (Ioo 0 d)) := by
  have he : (fun t => t-(T-d)) ⁻¹' Ioo 0 d = Ioo (T-d) T := by
    ext t
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← he]
  exact (measurePreserving_sub_right volume (T-d)).restrict_preimage measurableSet_Ioo

omit spatialPair in
private theorem shift_jet (ho : IsOpen Ω) (u : ℝ → H1 Ω)
    (hu : ∀ t ∈ Ioc (T-d) T, (u t).val 0 = a.U (t-(T-d))) :
    u =ᵐ[volume.restrict (Ioo (T-d) T)] fun t =>
      (⟨(a.w (t-(T-d))).val,(a.w (t-(T-d))).property.1⟩ : H1 Ω) := by
  have ha := a.agrees.filter_mono (ae_mono (Measure.restrict_mono_set _ Ioo_subset_Icc_self))
  filter_upwards [(shift_measure T d).quasiMeasurePreserving.ae ha,
    ae_restrict_mem measurableSet_Ioo] with t ht hT
  have he : (u t).val 0 = val Ω (a.w (t-(T-d))) :=
    (hu t (Ioo_subset_Ioc_self hT)).trans ht
  have hs : (u t).val 0 ∈ Solenoidal Ω := he.symm ▸ val_mem Ω _
  let v : X Ω := ⟨(u t).val,(u t).property,hs⟩
  have hv : v = a.w (t-(T-d)) := val_injective ho he
  exact Subtype.ext (congrArg (fun q : X Ω => q.val) hv)

/-- The free segment ends at the energy velocity at elapsed time d.
The prescribed force and both velocity traces are retained. -/
theorem segment {c : Chart Ω Γ} (h : Domain Ω Γ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 T))) (hd : 0 ≤ d) (hdT : d ≤ T)
    (hr : a.CurlRegular c) :
    ∃ r : Free.Segment c ν (T-d) T F z, r.U T = a.U d := by
  obtain ⟨u,ω,Dω,hu,hω,hinit,hc,he,htr⟩ := hr
  have hm : MapsTo (fun t => t-(T-d)) (Icc (T-d) T) (Icc 0 d) := by
    rintro t ⟨ht,hT⟩
    exact ⟨sub_nonneg.mpr ht,by linarith⟩
  have ha := a.shift_jet h.isOpen u hu
  refine ⟨{
    U := fun t => a.U (t-(T-d))
    u := u
    ω := ω
    Dω := Dω
    initial := by rw [sub_self, a.initial]
    initial_curl := hinit
    continuous := a.continuous.comp (continuous_id.sub continuous_const).continuousOn hm
    energy := (a.energy_H1.comp_measurePreserving (shift_measure T d)).ae_eq ha.symm
    value := hu
    curl := hω
    curl_continuous := hc
    curl_energy := he
    normal := fun _ ht => a.tangent _ (hm ht)
    vorticity := htr
    momentum := ?_ }, ?_⟩
  · intro φ hφ hk hs hdiv χ hχ hkχ hsχ
    refine (integral_congr_ae ?_).trans (a.shift_momentum h hf hd hdT φ hφ hk hs hdiv χ hχ hkχ hsχ)
    filter_upwards [ha] with t ht
    rw [ht]
  · exact congrArg a.U (sub_sub_cancel T d)

end LocalizedBoundary.EnergyVelocity
