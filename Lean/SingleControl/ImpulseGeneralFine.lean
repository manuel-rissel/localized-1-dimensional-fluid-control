module
public import SingleControl.ImpulseGeneralCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform bounds on solutions from the original mesh data -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
open SingleControl.Pulse.Cartesian.SlotEnergy
open SingleControl.Cone.Rough
open SingleControl.Calibration (signedDrift Cut)
open SingleControl.Pulse.Cartesian.Motion (Step Moves Thin)
variable {A E Γ Ω : Set Plane} {B C D J K L N R T h γ δ : ℝ} {f : Frame L}
  {ι : Type} [Fintype ι] {p : ι → Slot}
  {Y : Plane → Plane} {V₀ : H (interior A)} {dom : Domain (interior A) Γ}
  {l : VelocityInterpolation (interior A) K} {G : Load (interior A) T}
  {P : V (interior A) T →L[ℝ] Load (interior A) T}
open SingleControl.Pulse.Cartesian.LocalPath (ResidualCost Fits sampleFactor)
variable {r : Raw dom Y V₀ T γ h B p l G P}

def Fine (dom : Domain (interior A) Γ) (Y : Plane → Plane) (V₀ : H (interior A))
    (T γ B K M X₀ β C D L N h : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {p : ι → Slot} {l : VelocityInterpolation (interior A) K}
    {G : Load (interior A) T} {P : V (interior A) T →L[ℝ] Load (interior A) T}
    (r : Raw dom Y V₀ T γ h B p l G P),
    Bounded P M → ‖r.U 0‖ ≤ X₀ → ‖G‖ ≤ X₀ → Nonempty (Ready r β C D L N)

theorem fine (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ ∞ Y) (V₀ : H (interior A)) (hB : 0 < B)
    (hT : 0 ≤ T) (hγ : γ ∈ Ioc (0:ℝ) 1) {M : ℝ} (hm : 0 ≤ M) (X₀ K : ℝ) :
    ∃ β C D L N, 0 ≤ L ∧ 0 ≤ N ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, Fine dom Y V₀ T γ B K M X₀ β C D L N h := by
  obtain ⟨C,hC,hC',he⟩ := rule tube dom hY hB
  have hc := hB.le.trans hC
  obtain ⟨D,hd,hq⟩ := Calibration.all_controlled dom hc
  obtain ⟨H,_,hh⟩ := Flux.nonlinear dom C C hc hc
  let β := sampleFactor γ (quota dom V₀ B C T)
  have hβ : 0 ≤ β := by have := hγ.1; unfold β sampleFactor; positivity
  obtain ⟨U,hu,N,hn,hw⟩ := Calibration.Grid.uniform dom hT hγ.1 hβ (hc.trans hd) hm X₀ K
  have ht : Tendsto (fun h : ℝ => D*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul D).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨β,C,D,U,N,hu,hn,?_⟩
  filter_upwards [he,hw,LocalPath.fits_small γ (quota dom V₀ B C T) H C,
    ht.eventually (gt_mem_nhds zero_lt_one)] with h hr hv hs hD
  intro ι _ p l G P r hP hx hg
  have e := hr.2.estimates hC hC' hr.1 r
  obtain ⟨d⟩ := e.sample hγ.2 (D := H) hh hs
  let q := e.toCut d
  have hq' := hq q
  refine ⟨⟨e,d,⟨hq',hd,hD.le,?_,d.old,d.left⟩⟩⟩
  refine hv (B := P) (F := G) (Cut.grid hq' hd hD.le) hP ?_ hg
  rw [initial]
  exact hx

end SingleControl.ImpulseGeneral
