module
public import SingleControl.MeshPreSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical left limits after subtracting the passive packet -/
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

open SingleControl.Pulse.Cartesian.SlotEnergy
variable {r : Fin n → Scalar Ω} {i : Fin n}
  {σ : Fin n → Pulse.Slot} {γ h Δ : ℝ} {D₁ : Fin n → ℝ → Scalar Ω}

theorem left_value {s e : ℝ} {W : ℝ → Scalar Ω}
    (hs : s < e) (hc : ContinuousOn W (Icc 0 (e-s)))
    (hv : ∀ t ∈ Ico s e, vorticity Ω U t = W (t-s)) :
    Tendsto (vorticity Ω U) (𝓝[<] e) (𝓝 (W (e-s))) := by
  have ht : Tendsto (fun t => t-s) (𝓝[<] e) (𝓝[Icc 0 (e-s)] (e-s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.sub continuous_const).tendsto e).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs] with t h
    exact ⟨sub_nonneg.mpr h.1.le,by linarith [h.2]⟩
  refine ((hc _ (right_mem_Icc.mpr (sub_nonneg.mpr hs.le))).tendsto.comp ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with t h
  exact (hv t (Ioo_subset_Ico_self h)).symm

theorem left_remainder (hp : Pulse.Packed T Δ σ)
    (hv : Tendsto (vorticity Ω U) (𝓝[<] (σ i).stop) (𝓝 (r i)))
    (hc : ContinuousOn (D₁ i) (Flux.times (σ i).stop (σ i).r)) :
    Tendsto (remainder σ D₁ (vorticity Ω U)) (𝓝[<] (σ i).stop)
      (𝓝 (r i - D₁ i (σ i).stop)) := by
  have he := sub_lt_self (σ i).stop (pow_pos (σ i).pos 2)
  have hlim : Tendsto (D₁ i) (𝓝[<] (σ i).stop) (𝓝 (D₁ i (σ i).stop)) := by
    apply (hc _ (right_mem_Icc.mpr he.le)).tendsto.mono_left
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    exact mem_of_superset (Ioo_mem_nhdsLT he) Ioo_subset_Icc_self
  refine (hv.sub hlim).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT he] with t ht
  rw [remainder,active_during hp (show t ∈ (σ i).window from ht)]

end SingleControl.Mesh
