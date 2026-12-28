module
public import SingleControl.PulseArcMoments

/-! # The physical drift and the two arclength traces -/

@[expose] public noncomputable section
namespace SingleControl.PulseRestart.Arc
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open SingleControl.ImpulseGeneral SingleControl.ImpulseData
open SingleControl.ImpulseGeneral.ExtensionBounds (jet jet_path)
open Planar.WallData (Wall)
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ} {c : Wall dom}
  {T b d M B δ : ℝ} {q : ℝ → ℝ} {f : Frame c.L} {tube : Tube f A E δ}
  {s : Switched.Stream} {v : H1 (interior A)}
variable {κ : ℕ → Type} [∀ n, Fintype (κ n)] {m : ℕ}
  {p : ∀ n, κ n × Fin m → Slot} {h : ℕ → ℝ}
variable {u : Series c T b M d q h p}
open SingleControl.AppendixWall (Correction)
variable {a : Bounds u f s v B} {hc : c.path = f.point}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {J₀ : E₀ →ₗ[ℝ] H (interior A)} {Y₀ : E₀} {z : Lp E₀ 2 (time T)} {Z : Correction c.L T}

omit [∀ n, Fintype (κ n)] in
theorem Bounds.trace (a : Bounds u f s v B) (tube : Tube f A E δ)
    (n : ℕ) (t r : ℝ) :
    AppendixWall.normalSignal dom s (NormalProfile.amplitude q (u.coefficient n)) t (f.point r) =
      u.normal n t r :=
  a.normal.trace_amplitude tube (u.factorization n) t r

omit [∀ n, Fintype (κ n)] in
theorem Bounds.scalar (a : Bounds u f s v B) (hc : c.path = f.point)
    (n : ℕ) (i : κ n × Fin m) (t r : ℝ) :
    ExtensionBounds.lift a.ext ((u.plan n).scalar i) t (f.point r) =
      (u.plan n).scalar i t r := by
  rw [← hc]
  exact ExtensionBounds.lift_trace a.ext ((u.plan n).periodic i) t r

omit [∀ n, Fintype (κ n)] in
theorem Bounds.normal_part (a : Bounds u f s v B) (tube : Tube f A E δ) :
    ∀ᵐ t ∂time T, NormalProfile.signal c q u.nr T t • v.val 0 = u.limit t • v.val 0 := by
  filter_upwards [NormalProfile.signal_ae u.periodic u.nr u.target T] with t ht
  rw [ht]
  by_cases hq : q = 0
  · have hl := a.normal
    rw [hq] at hl
    have hv : v = 0 := hl.unique tube (NormalProfile.zero_lift dom f)
    rw [hv]
    change _ • (0 : H (interior A)) = _ • (0 : H (interior A))
    simp
  · rw [NormalProfile.amplitude_of_ne hq]

theorem Moments.drift_eq (w : Moments a tube hc η J₀ Y₀ z Z) :
    ImpulseData.flow J₀ (combined Y₀ (NormalProfile.signal c q u.nr T) z) =ᵐ[time T]
      fun t => u.limit t • v.val 0 + J₀ (z t) := by
  filter_upwards [combined_ae Y₀ (NormalProfile.signal c q u.nr T) z,
    a.normal_part tube] with t he ht
  rw [ImpulseData.flow,he,map_add,map_smul,w.normal,ht]

theorem Moments.multiplier (w : Moments a tube hc η J₀ Y₀ z Z)
    {H₀ : ℝ → Scalar (interior A) →L[ℝ] H (interior A)}
    (hm : Multiplies T (ImpulseData.flow J₀ (combined Y₀ (NormalProfile.signal c q u.nr T) z)) H₀) :
    Multiplies T (fun t => u.limit t • v.val 0 + J₀ (z t)) H₀ := by
  filter_upwards [w.drift_eq,hm] with t he ht
  change ImpulseData.flow _ _ _ = u.limit t • v.val 0 + J₀ (z t) at he
  rw [← he]
  exact ht

end SingleControl.PulseRestart.Arc
