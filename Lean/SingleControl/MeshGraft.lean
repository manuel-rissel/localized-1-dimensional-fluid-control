module
public import SingleControl.MeshIntervalRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joining the velocity and its rate across one jump -/
@[expose] public noncomputable section
namespace SingleControl.Mesh
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reset SingleControl.JointWall
open SingleControl.Cone.Rough SingleControl.Wall
open scoped Topology ContDiff
set_option maxHeartbeats 600000
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {c : Arcs Ω Γ} {p : Densities c}
  {Y : H Ω} {φ α β : ℝ → ℝ} {T a b d s e w η ε : ℝ}
  {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
  {F : C(K,Drive Ω T)} {x : Solenoidal Ω} {q z : Scalar Ω}
  {A B : L → ℝ → ℝ} {G D : C(L,Signals c T)} {I J : Set ℝ}
  {f : Drive Ω T} {g : Signals c T} {Q : Scalar Ω →L[ℝ] Scalar Ω}
  {n : ℕ} {τ : Fin n → ℝ} {ts : List ℝ}

open SingleControl.Pulse.Cartesian hiding recover
open scoped InnerProductSpace
variable {R : ℝ} {l : VelocityInterpolation Ω R}
  {M : ℝ → Scalar Ω →L[ℝ] H Ω} {P : V Ω T →L[ℝ] Load Ω T}
  {u v : ℝ → X Ω} {U W : ℝ → H Ω} {D₀ : Load Ω T} {y : H Ω}

def graft {E : Type} (b : ℝ) (u v : ℝ → E) : ℝ → E :=
  (Iio b).piecewise u v

section
variable {E : Type} {r r' : ℝ → E}

theorem graft_left {t : ℝ} (ht : t < b) : graft b r r' t = r t := by
  simp [graft,ht]

theorem graft_right {t : ℝ} (ht : b ≤ t) : graft b r r' t = r' t := by
  simp [graft,not_lt.mpr ht]

theorem graft_prior (a b : ℝ) (r r' : ℝ → E) :
    graft b r r' =ᵐ[volume.restrict (Icc a b)] r := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => graft_left ht.2

theorem graft_after (b T : ℝ) (r r' : ℝ → E) :
    graft b r r' =ᵐ[volume.restrict (Icc b T)] r' :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ ht => graft_right ht.1

theorem both {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Icc a b), P t)
    (h' : ∀ᵐ t ∂volume.restrict (Icc b T), P t) :
    ∀ᵐ t ∂volume.restrict (Icc a T), P t := by
  apply ae_restrict_of_ae_restrict_of_subset
    (show Icc a T ⊆ Icc a b ∪ Icc b T from fun t ht =>
      (le_total t b).imp (fun he => ⟨ht.1,he⟩) (fun he => ⟨he,ht.2⟩))
  exact (ae_restrict_union_iff _ _ _).mpr ⟨h,h'⟩

theorem graft_mem [NormedAddCommGroup E]
    (h : MemLp r 2 (volume.restrict (Icc a b)))
    (h' : MemLp r' 2 (volume.restrict (Icc b T))) :
    MemLp (graft b r r') 2 (volume.restrict (Icc a T)) := by
  refine MemLp.piecewise measurableSet_Iio ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Iio]
    exact h.mono_measure (Measure.restrict_mono_set _ (show Iio b ∩ Icc a T ⊆ Icc a b from
      fun t ht => ⟨ht.2.1,le_of_lt ht.1⟩))
  rw [compl_Iio,Measure.restrict_restrict measurableSet_Ici]
  exact h'.mono_measure (Measure.restrict_mono_set _ (show Ici b ∩ Icc a T ⊆ Icc b T from
    fun t ht => ⟨ht.1,ht.2.2⟩))
end

theorem graft_rate (b : ℝ) (l : VelocityInterpolation Ω R) (D₀ : Load Ω T)
    (M : ℝ → Scalar Ω →L[ℝ] H Ω) (u v : ℝ → X Ω) :
    rate l D₀ M (graft b u v) = graft b (rate l D₀ M u) (rate l D₀ M v) := by
  ext t : 1
  rcases lt_or_ge t b with h|h
  · rw [graft_left h]
    exact rate_congr (graft_left h)
  rw [graft_right h]
  exact rate_congr (graft_right h)

end SingleControl.Mesh
