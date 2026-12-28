module
public import SingleControl.InteriorBridgeDense

/-! # From dense pairs to all mixed interactions on a smaller disk -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

open Moments
variable {H f g : Plane → ℝ} {U : Set Plane}

private theorem from_dense (hi : LocallyIntegrable H volume)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (ht : HasCompactSupport g)
    (h : ∀ y ∈ U, (∫ x, H x * bracket g (move f y) x) = 0) (hy : y ∈ closure U) :
    (∫ x, H x * bracket g (move f y) x) = 0 := by
  have hm := (paired_transform 0 hi hg ht hf hc).1
  have he : U ⊆ (paired H g f) ⁻¹' {0} := by
    intro t hh
    change paired H g f t = 0
    exact (paired_eq hi hg ht hf t).trans (h t hh)
  exact (paired_eq hi hg ht hf y).symm.trans
    (closure_minimal he (isClosed_singleton.preimage hm) hy)

theorem complete_pairs (hi : LocallyIntegrable H volume)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : ∀ y ∈ U, ∀ z ∈ U, (∫ x, H x * bracket (move f y) (move f z) x) = 0)
    (hy : y ∈ closure U) (hz : z ∈ closure U) :
    (∫ x, H x * bracket (move f y) (move f z) x) = 0 := by
  refine from_dense hi hf hc (move_smooth hf y) (move_compact hc y) ?_ hz
  intro t ht
  rw [bracket_symm]
  exact from_dense hi hf hc (move_smooth hf t) (move_compact hc t) (h t ht) hy

/-- The scalar dual hypotheses follow from the appropriate return rule.
The disk is fixed before taking any annihilator. -/
def Kills (O : Set Plane) (E : Submodule ℝ (Field)) (H : Plane → ℝ) : Prop :=
  ∀ u v, Supported O u → Supported O v → Steady u → u ∈ E → v ∈ E →
    (∫ x, H x * TwoDisk.mixed u v x) = 0

theorem Many.pairing (ho : IsOpen O) (h : Many O E A) :
    ∃ p ρ, 0 < ρ ∧ closure (disk p ρ) ⊆ O ∧ ∀ H : Plane → ℝ,
      LocallyIntegrable H volume → Kills O E H → ∀ f g : Plane → ℝ,
        ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk p ρ →
        ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, H x * bracket f g x) = 0 := by
  let P (b : Plane → ℝ) := ∀ H : Plane → ℝ, LocallyIntegrable H volume → Kills O E H →
    (∫ x, H x * b x) = 0
  obtain ⟨p,ρ,k,U,hρ,hD,hk,hn,hs,hU,hp⟩ := h.common (P := P) ho
    (fun u v hu hv he hm hm' _ _ hH => hH u v hu hv he hm hm')
  have hr := half_pos hρ
  have hd := sub_pos.mpr (half_lt_self hρ)
  refine ⟨p,ρ-ρ/2,hd,(closure_disk_small hd (by linarith)).trans hD,?_⟩
  intro H hi hH f g hf hc hfs hg ht
  refine SingleControl.Disk.mixed_pairing hi hr (half_lt_self hρ)
    hk hn hs hk hn hs ?_ hf hc hfs hg ht
  intro y hy z hz
  have hkc : HasCompactSupport k := by
    apply compact_of_radius hr
    intro x hx
    have he : Planar.Profile.sq (x-0) < (ρ/2)^2 := hs hx
    simpa only [sub_zero] using he.le
  refine complete_pairs hi hk hkc ?_ (hU hy) (hU hz)
  intro q hq t ht'
  rw [← mixed_fields]
  exact hp q hq t ht' H hi hH

end SingleControl.InteriorBridge.Scales
