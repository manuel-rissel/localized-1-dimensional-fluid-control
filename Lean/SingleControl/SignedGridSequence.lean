module
public import SingleControl.SignedGridMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Refined clocks of exact total length and a common weak wall limit -/
@[expose] public noncomputable section
namespace SingleControl.Signed
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.CollarWave SingleControl.Pulse.Cartesian SingleControl.Cone.Rough
open Planar.ArcControl SingleControl.Separate
open scoped Topology ContDiff
set_option maxHeartbeats 950000

open SingleControl.Cone.Passive
variable {A E Γ : Set Plane} {dom : Domain (interior A) Γ}
    {c : Arcs (interior A) Γ} {p : Densities c} {Y : H (interior A)}
    {L δ θ t h u τ T M N α l Q gain lo hi B B₁ J O R D : ℝ}
    {K K₀ U I : Set ℝ} {φ b ψ : ℝ → ℝ} {f : Frame L}
    {tube : Tube f A E δ} {v₀ : Setup f c p φ}
    {B₀ : Inlet.Band p t} {i j : Inlet.Fibre p t}
    {F : Finset (Probe I)} {e : Persistent dom B₀ F U} {q : Window B₀ U u}
    {a : Aligned f c v₀.θ} {band : Band f (interior A) E δ R}
    {prep : Calibration.Preparation b} {m : Cut.OutwardLift p v₀.Y₀}
    {b₀ : ↥F → ℝ}

open SingleControl.WavePacket SingleControl.WavePacket.Word
variable {W G : List (Leg q.levels)} {η : ℕ → ℝ}
  {y : Cone.Rough.BoundaryData c}
  {plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O}


variable {a₀ b₁ : ℝ}

theorem mesh_choice (h₀ : a₀ < b₁) {P : ℕ → ℝ → Prop}
    (h : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ → P n h) :
    ∃ (k : ℕ → ℕ) (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) ∧
      ∀ n, (k n:ℝ)*r n = b₁-a₀ ∧ 0 < r n ∧ P (k n) (r n) := by
  have hw := sub_pos.mpr h₀
  have hv : Tendsto (fun n : ℕ => (b₁-a₀)/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop _,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hw (Nat.cast_pos.mpr hn)
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hv.eventually h).and (eventually_gt_atTop 0))
  have he := tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left n m) tendsto_id
  refine ⟨fun n => m+n,fun n => (b₁-a₀)/(m+n : ℕ),hv.comp he,fun n => ?_⟩
  obtain ⟨hn,hk⟩ := hm (m+n) (Nat.le_add_right _ _)
  have hp : 0 < ((m+n : ℕ) : ℝ) := Nat.cast_pos.mpr hk
  have hh := mul_div_cancel₀ (b₁-a₀) hp.ne'
  exact ⟨hh,div_pos hw hp,hn _ hh⟩

theorem GridPlan.sequence
    (plan : GridPlan tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O)
    (hψ : Inlet.Trace c (copies dom B₀ F j u ψ))
    (hy : ⇑y =ᵐ[Cone.Inlet.ds c] copies dom B₀ F j u ψ)
    (hT : 0 < T) (h₀ : a₀ < b₁)
    (hd : ∀ᶠ h : ℝ in 𝓝[>] 0,
      Nonempty (GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h))
    (P : ℕ → ∀ h, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D h → Prop)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ n : ℕ, (n:ℝ)*h = b₁-a₀ → ∀ g, P n h g) :
    ∃ (k : ℕ → ℕ) (r : ℕ → ℝ)
      (d : ∀ n, GridTrial tube v₀ a band q e j m K α b₀ τ M N prep ψ gain lo hi B J O W G T D (r n))
      (z : Calibration.Wall L),
      Tendsto r atTop (𝓝[>] 0) ∧
      (∀ n, (k n:ℝ)*r n = b₁-a₀ ∧ 0 < r n ∧ P (k n) (r n) (d n)) ∧
      ‖z‖ ≤ Calibration.correctionConstant gain M B J lo hi * T * Real.sqrt L ∧
      Normalized tube dom y z r (fun n => (d n).packet) := by
  obtain ⟨k,r,hr,hk⟩ := mesh_choice (P := fun n h => ∃ g, P n h g) h₀ (by
    filter_upwards [hd,hp] with h hg hh
    obtain ⟨g⟩ := hg
    exact fun n hn => ⟨g,hh n hn g⟩)
  choose d hwd using fun n => (hk n).2.2
  obtain ⟨z,p,hp,hz,hn⟩ := plan.incoming hψ hy hT hr d
  exact ⟨k ∘ p,r ∘ p,fun n => d (p n),z,hr.comp hp.tendsto_atTop,
    fun n => ⟨(hk _).1,(hk _).2.1,hwd _⟩,hz,hn⟩

end SingleControl.Signed
