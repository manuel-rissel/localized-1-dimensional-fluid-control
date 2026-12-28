module

public import Planar.InteriorProof.VortexSupport

/-! # Curl identities for the three physical summands -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set hiding center
open Filter MeasureTheory LocalizedBoundary
open LocalizedBoundary.Spatial hiding turn
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Shifts
open scoped Real

variable {dom : Domain Ω Γ} {a : ℝ} {z : Plane}

/-- The curl of the specified velocity is the Laplacian of this stream. -/
structure StreamFor (p : Plane → ℝ) (u : X Ω) : Prop where
  smooth : ContDiff ℝ ∞ p
  eq : ⇑(curl Ω u) =ᵐ[volume.restrict Ω] planarLap p

variable {p q : Plane → ℝ} {u v : X Ω}

theorem StreamFor.add (hp : StreamFor p u) (hq : StreamFor q v) : StreamFor (p+q) (u+v) := by
  refine ⟨hp.smooth.add hq.smooth,?_⟩
  rw [map_add,lap_plus hp.smooth hq.smooth]
  exact (Lp.coeFn_add _ _).trans (hp.eq.add hq.eq)

theorem StreamFor.sub (hp : StreamFor p u) (hq : StreamFor q v) : StreamFor (p-q) (u-v) := by
  refine ⟨hp.smooth.sub hq.smooth,?_⟩
  rw [map_sub,lap_minus hp.smooth hq.smooth]
  exact (Lp.coeFn_sub _ _).trans (hp.eq.sub hq.eq)

theorem StreamFor.neg (hp : StreamFor p u) : StreamFor (-p) (-u) := by
  refine ⟨hp.smooth.neg,?_⟩
  rw [map_neg,lap_neg hp.smooth]
  exact (Lp.coeFn_neg _).trans hp.eq.neg

def outer (a : ℝ) (z : Plane) := move (coreStream (2*a) (5*a/2)) z

def medium (a : ℝ) (z : Plane) (d : ℂ) :=
  move (coreStream (a/20) (a/10)) (center z d)

def small (a : ℝ) (z : Plane) (p : ℂ) :=
  move (Seed.stream (a/1000)) (center z p)

def pair (a : ℝ) (z : Plane) (u : ℂ) := medium a z (u*a) + small a z (u*Centres.p a)

theorem outer_for (dom : Domain Ω Γ) (ha : 0 < a) (z : Plane) :
    StreamFor (outer a z) (large dom a z) :=
  ⟨move_smooth (core_smooth (by positivity) (by linarith)) _,
    vortex_curl dom z (core_smooth (by positivity) (by linarith)) (core_compact _ (by positivity))⟩

theorem medium_for (dom : Domain Ω Γ) (ha : 0 < a) (z : Plane) (d : ℂ) :
    StreamFor (medium a z d) (middle dom a (center z d)) :=
  ⟨move_smooth (core_smooth (by positivity) (by linarith)) _,
    vortex_curl dom _ (core_smooth (by positivity) (by linarith)) (core_compact _ (by positivity))⟩

theorem small_for (dom : Domain Ω Γ) (ha : 0 < a) (z : Plane) (p : ℂ) :
    StreamFor (small a z p) (vortex dom (Seed.stream (a/1000)) (center z p)) :=
  ⟨move_smooth (Seed.stream_smooth _) _,
    vortex_curl dom _ (Seed.stream_smooth _) (Seed.stream_compact (by positivity))⟩

theorem pair_for (dom : Domain Ω Γ) (ha : 0 < a) (z : Plane) (u : ℂ) :
    StreamFor (pair a z u) (Shifts.smaller dom a z u) :=
  (medium_for dom ha z _).add (small_for dom ha z _)

theorem outer_placed (ha : 0 < a) (z : Plane) : Placed z 0 (5*a/2) (outer a z) := by
  simpa only [show center z 0 = z by simp [center],outer] using
    core_placed z 0 (2*a) (by positivity : 0 < 5*a/2)

theorem medium_placed (ha : 0 < a) (z : Plane) (d : ℂ) :
    Placed z d (a/10) (medium a z d) := core_placed z d _ (by positivity)

theorem small_placed (ha : 0 < a) (z : Plane) (p : ℂ) :
    Placed z p (a/1000) (small a z p) := seed_placed z p (by positivity)

theorem outer_steady (ha : 0 < a) (z : Plane) : Moments.selfCurl (outer a z) = 0 :=
  steady_move (core_smooth (by positivity) (by linarith))
    (core_circular (by positivity) (by linarith)).steady

theorem medium_steady (ha : 0 < a) (z : Plane) (d : ℂ) :
    Moments.selfCurl (medium a z d) = 0 :=
  steady_move (core_smooth (by positivity) (by linarith))
    (core_circular (by positivity) (by linarith)).steady

theorem small_steady (a : ℝ) (z : Plane) (p : ℂ) :
    Moments.selfCurl (small a z p) = 0 :=
  steady_move (Seed.stream_smooth _) (Seed.self_zero _)

end Planar.Interior.Passage
