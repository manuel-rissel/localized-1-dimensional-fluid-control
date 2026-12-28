module
public import SingleControl.ImpulseDataActs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first cell identity gives the multiplier of the combined drift -/
@[expose] public noncomputable section
namespace SingleControl.ImpulseData
open Set Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Rough SingleControl.ImpulseGeneral
open SingleControl.Pulse SingleControl.Pulse.Cartesian
open scoped ContDiff InnerProductSpace
variable {A E Γ Ω : Set Plane} {B J K T h γ δ t : ℝ}
  {κ : Type} [Fintype κ] {m : ℕ} {p : κ × Fin m → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
  {r : Raw dom Y V₀ T γ h B p l G P}
  {η : Type} [Fintype η] {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]


variable {J₀ : E₀ →ₗ[ℝ] H (interior A)} {e : η → E₀} {Y₀ : E₀}
  {M : Fields (interior A) η} {U : Scalar (interior A) →L[ℝ] H (interior A)}

omit [Fintype η] in
theorem field_acts (he : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)]
    fun x => vector (M.value j x)) (j : η) : Acts (M.op j) (J₀ (e j)) := by
  intro u
  filter_upwards [M.acts j u,he j] with x hx hy
  rw [hx,hy]

theorem effective (hu : Acts U V₀) (hY : J₀ Y₀ = V₀)
    (he : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (M.value j x))
    (c : Cells T h p) (σ : κ × Fin m → ℝ → ℝ) (w : η → κ × Fin m → ℝ) (t : ℝ) :
    Acts (c.effective σ U M w t) (J₀ (drift c σ Y₀ e w t)) := by
  simp only [Cells.effective,op_eq,drift,map_add,map_smul,map_sum,hY]
  exact (hu.scale _).add (Acts.sum fun j => (field_acts he j).scale _)

theorem multiplier (r : Raw dom Y V₀ T γ h B p l G P) (c : Cells T h p)
    (hu : Acts U V₀) (hY : J₀ Y₀ = V₀)
    (he : ∀ j, ⇑(J₀ (e j)) =ᵐ[volume.restrict (interior A)] fun x => vector (M.value j x))
    {w : η → κ × Fin m → ℝ} {z : Lp E₀ 2 (time T)}
    (hz : ∀ᵐ t ∂time T, z t = r.a t • Y₀ + drift c r.σ Y₀ e w t) :
    Multiplies T (flow J₀ z) (fun t => r.N t + c.effective r.σ U M w t) := by
  filter_upwards [r.background,hz] with t ht hq
  change Acts (r.N t + c.effective r.σ U M w t) (J₀ (z t))
  rw [hq,map_add,map_smul,hY]
  exact Acts.add ht (effective hu hY he c r.σ w t)

end SingleControl.ImpulseData

