module
public import SingleControl.ClearanceBridgeCyclesList

/-! # Preserving the individual reversal certificates during time dilation -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge.Playback
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

variable {w e : ℝ}

theorem scale_piece (h : Piece (ν*a) (ν*b) w e α) (hν : 0 < ν) :
    Piece a b w e (amplitude ν α) := by
  have hc := IsCompact.image (s := tsupport α) h.compact
    (continuous_id.div_const ν : Continuous (fun t : ℝ => t/ν))
  have hi : (fun t => t/ν) '' Ioo (ν*a) (ν*b) ⊆ Ioo a b := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(lt_div_iff₀' hν).mpr ht.1,(div_lt_iff₀' hν).mpr ht.2⟩
  have he (t) : Pulse.primitive (amplitude ν α) t = Pulse.primitive α (ν*t) :=
    Pulse.rescale_primitive hν α t
  have hm : MapsTo (fun t => ν*t) (Icc 0 b) (Icc 0 (ν*b)) :=
    fun _ ht => ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩
  refine ⟨contDiff_const.mul (h.smooth.comp (contDiff_const.mul contDiff_id)),
    hc.of_isClosed_subset (isClosed_tsupport _) (amplitude_support hν (Subset.refl _)),
    (amplitude_support hν h.support).trans hi,(he b).trans h.total,?_⟩
  · intro t ht
    rw [he]
    exact h.bound _ (hm ht)

theorem divide_piece (h : Piece a b w e α) (hν : 0 < ν) :
    Piece (a/ν) (b/ν) w e (amplitude ν α) := by
  apply scale_piece _ hν
  rwa [mul_div_cancel₀ _ hν.ne',mul_div_cancel₀ _ hν.ne']

theorem Cycles.scale (h : Cycles η a b α) (hν : 0 < ν) :
    Cycles η (a/ν) (b/ν) (amplitude ν α) := by
  induction h with
  | idle hη a =>
    rw [show amplitude ν 0 = 0 by funext; simp [amplitude]]
    exact .idle hη _
  | pair ha hab hbd hw he h₁ h₂ =>
    rw [amplitude_add]
    exact .pair (div_nonneg ha hν.le) (div_lt_div_of_pos_right hab hν)
      (div_lt_div_of_pos_right hbd hν) hw he (divide_piece h₁ hν) (divide_piece h₂ hν)
  | append h h' ih ih' =>
    rw [amplitude_add]
    exact ih.append ih'

/-- The concatenation before the terminal unbalanced cut is built from
pairs of opposite fluxes. Idle time before and after playback is allowed. -/
structure Execution (a b L η : ℝ) (α : ℝ → ℝ) : Prop extends Window a b L η α where
  split : ∃ r s : ℝ, a ≤ r ∧ r ≤ s ∧ s ≤ b ∧ ∃ γ δ,
    Cycles (η/2) r s γ ∧ Window s b L (η/2) δ ∧ α = γ + δ

theorem Execution.earlier (h : Execution b T L η α) (hab : a ≤ b) : Execution a T L η α := by
  obtain ⟨r,s,hr,hs,ht,q⟩ := h.split
  exact ⟨h.toWindow.earlier hab,r,s,hab.trans hr,hs,ht,q⟩

theorem Execution.coast (h : Execution a b L η α) (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : b ≤ T) : Execution a T L η α := by
  obtain ⟨r,s,hr,hs,hb,γ,δ,hγ,hδ,he⟩ := h.split
  exact ⟨h.toWindow.coast ha hab ht,r,s,hr,hs,hb.trans ht,γ,δ,hγ,
    hδ.coast ((ha.trans hr).trans hs) hb ht,he⟩

theorem Execution.scale (h : Execution (ν*a) (ν*b) L η α) (hν : 0 < ν) :
    Execution a b L η (amplitude ν α) := by
  obtain ⟨r,s,hr,hs,ht,γ,δ,hγ,hδ,he⟩ := h.split
  refine ⟨h.toWindow.scale hν,r/ν,s/ν,(le_div_iff₀' hν).mpr hr,
    div_le_div_of_nonneg_right hs hν.le,(div_le_iff₀' hν).mpr ht,_,_,hγ.scale hν,
    Window.scale (α := δ) ?_ hν,?_⟩
  · rwa [mul_div_cancel₀ _ hν.ne']
  rw [he,amplitude_add]

end SingleControl.ClearanceBridge.Playback
