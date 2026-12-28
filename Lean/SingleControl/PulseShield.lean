module

public import SingleControl.PulseElliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Elliptic comparison with an increasing function of depth

A positive excess over the outer value first has a maximum in the collar.
Subtract the increasing function of depth and maximize again in the closed
collar. The second maximum is strictly inside. This avoids a regularity
assumption on a comparison function across the interface with the core.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary.Spatial (Plane)

variable {L δ M : ℝ} {A E : Set Plane} {ψ : Plane → ℝ} {f : Frame L}

theorem Tube.elliptic_compare (T : Tube f A E δ)
    (hψ : Twice A ψ) (hw : ∀ x ∈ frontier A, ψ x ≤ M)
    (hE : ∀ x ∈ E, 0 < laplace ψ x)
    {u v w : ℝ → ℝ} (hu : ∀ y, HasDerivAt u (v y) y) (hv : ∀ y, HasDerivAt v (w y) y)
    (h₀ : u 0 = 0) (hmono : StrictMono u)
    (hs : ∀ s, ∀ d ∈ Ioo (0:ℝ) δ, w d + f.gamma s d * v d < laplace ψ (f.chart s d))
    (x : Plane) (hx : x ∈ A) : ψ x ≤ M + u δ := by
  by_contra! h
  obtain ⟨z,hz,hmax⟩ := T.compact.exists_isMaxOn ⟨x,hx⟩ hψ.cont
  have hm : M + u δ < ψ z := h.trans_le (hmax hx)
  have hn : 0 < u δ := h₀ ▸ hmono T.depth
  have hi : z ∈ interior A := by
    by_contra he
    have hh : z ∈ frontier A := by rw [T.compact.isClosed.frontier_eq]; exact ⟨hz,he⟩
    linarith [hw z hh]
  have he := hψ.at_max hi hmax
  rw [T.part] at hi
  rcases hi with ⟨⟨s,d⟩,⟨hs₀,hd⟩,hz'⟩ | hcore
  case inr => exact (hE _ hcore).not_ge he
  change f.chart s d = z at hz'
  change d ∈ Ioo (0:ℝ) δ at hd
  let F := fun p : Plane => ψ (f.map p) - u p.2
  have hc : ContinuousOn F (Icc 0 L ×ˢ Icc 0 δ) :=
    (hψ.cont.comp f.cmap.continuousOn (fun p hp => T.chart_mem p.1
      ⟨hp.2.1,by linarith [hp.2.1,hp.2.2]⟩)).sub
      ((continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt).comp
        continuous_snd).continuousOn
  have hmem : (s,d) ∈ Icc 0 L ×ˢ Icc 0 δ :=
    ⟨Ico_subset_Icc_self hs₀,Ioo_subset_Icc_self hd⟩
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hF⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(s,d),hmem⟩ hc
  change y ∈ Icc (0:ℝ) δ at hy
  have hh : ψ z - u d ≤ ψ (f.chart r y) - u y := by rw [← hz']; exact hF hmem
  have hy' : y ∈ Ioo (0:ℝ) δ := by
    have hlt := hmono hd.2
    constructor
    · refine lt_of_le_of_ne hy.1 ?_
      intro he'
      rw [← he',h₀,f.at_wall] at hh
      have hq : f.point r ∈ frontier A := by rw [T.wall]; exact mem_range_self _
      linarith [hw _ hq]
    · refine lt_of_le_of_ne hy.2 ?_
      intro he'
      rw [he'] at hh
      have hq : ψ (f.chart r δ) ≤ ψ z := hmax
        (T.chart_mem r ⟨T.depth.le,by linarith [T.depth]⟩)
      linarith
  have hmy : IsMaxOn (fun q => ψ (f.chart r q)-u q) (Icc 0 δ) y :=
    fun q hq => hF (a := (r,q)) ⟨hr,hq⟩
  have hmx (q : ℝ) : ψ (f.chart q y) ≤ ψ (f.chart r y) := by
    have hp : Function.Periodic (fun q => f.chart q y) L := fun q => f.add_period q y
    have hq := hp.zsmul (toIcoDiv f.length 0 q) (toIcoMod f.length 0 q)
    rw [toIcoMod_add_toIcoDiv_zsmul] at hq
    rw [hq]
    exact (sub_le_sub_iff_right (u y)).mp (hF (a := (toIcoMod f.length 0 q,y))
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico' f.length q),hy⟩)
  exact (hs r y hy').not_ge (T.critical hψ hy' hu (hv y) hmy hmx)

end SingleControl.Pulse.Cartesian
