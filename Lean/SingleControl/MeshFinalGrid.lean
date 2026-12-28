module
public import SingleControl.MeshKinetic
public import SingleControl.CalibrationVariation
public import SingleControl.PulseCoast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering free evolution after the last kick -/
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

variable {ι : Type*} [Fintype ι] {σ : ι → Pulse.Slot} {Z : ℝ → Scalar Ω}
  {w' : V Ω T} {Δ γ h κ C : ℝ}
  (k : Calibration.Grid dom T Δ γ h κ C σ Z l D₀ w')

include k in
theorem impulse_late (hend : ∀ i, (σ i).stop ≤ b) {t : ℝ} (ht : b ≤ t) (z : X Ω) :
    k.impulse t z = k.impulse b z := by
  have hm (i : ι) : Ioc 0 t ∩ Flux.times (σ i).stop (σ i).r =
      Ioc 0 b ∩ Flux.times (σ i).stop (σ i).r := Set.ext (fun _ =>
    ⟨fun h => ⟨⟨h.1.1,h.2.2.trans (hend i)⟩,h.2⟩,
     fun h => ⟨⟨h.1.1,h.1.2.trans ht⟩,h.2⟩⟩)
  simp only [Calibration.Grid.impulse,hm,hend,fun i => (hend i).trans ht,ite_true]

include k in
theorem grid_final (hb : 0 ≤ b) (hend : ∀ i, (σ i).stop ≤ b)
    (hf : BodyOnly b D₀ f) : FinalBalance l b f w' k.U := by
  obtain ⟨B,hB⟩ := k.bounded
  refine final_balance (x := k.U 0) hb hf
    (fun t ht => k.tangent t (Icc_subset_Icc_left hb ht))
    (k.agrees.mono fun _ h' => h'.symm) ⟨B,?_⟩ (k.impulse b) ?_
  · filter_upwards [k.represents,hB] with t ht he
    rwa [ht]
  intro t ht z
  exact (k.tested t (Icc_subset_Icc_left hb ht) z).trans
    (congrArg (_ + ·) (impulse_late k hend ht.1 z))

theorem load_late (dom : Domain Ω Γ) (hb : 0 ≤ b) (f : Drive Ω T)
    (hm : Multiplies T (fun t => α t • Y) M) (hp : Transported P M)
    (ha : ∀ᵐ t ∂volume.restrict (Icc b T), α t = 0)
    (hg : ∀ᵐ t ∂volume.restrict (Icc b T), g t = 0)
    (v : V Ω T) : BodyOnly b (wallLoad dom 1 f g+P v) f := by
  have hi : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left hb
  filter_upwards [ha,hg,ae_restrict_of_ae_restrict_of_subset hi (wallSignal_ae dom g),
    ae_restrict_of_ae_restrict_of_subset hi
      (wall_off hp hm v f (wallSignal dom c T g) 1)] with t ht he ha' hv
  exact hv (by rw [ht,zero_smul]) (by rw [ha',he,map_zero])

end SingleControl.Mesh
