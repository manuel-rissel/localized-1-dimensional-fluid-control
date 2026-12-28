module

public import SingleControl.PulseFlux
import Mathlib.Tactic.Positivity

/-!
# Continuous L² representatives of physical slots

These representatives carry the pointwise and integral estimates to
the Sobolev velocity equation, including the instantaneous transport
at the right endpoint.
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian
open Set Real Filter Topology MeasureTheory Cylinder
open LocalizedBoundary LocalizedBoundary.Spatial

variable {L δ ρ C K e : ℝ} {A E Γ : Set Plane} {f : Frame L}
  {u : Flow} {Y : Plane → Plane} {a b : ℝ → ℝ}

theorem time_scalar (ha : IsCompact A) {I : Set ℝ} (hi : IsCompact I)
    (hu : ContinuousOn (Function.uncurry u) (I ×ˢ A)) :
    ∃ P : ℝ → Scalar (interior A), ContinuousOn P I ∧
      ∀ t ∈ I, ⇑(P t) =ᵐ[volume.restrict (interior A)] u t := by
  classical
  have hc (t : ℝ) (ht : t ∈ I) : ContinuousOn (u t) A :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  let P := fun t => if h : t ∈ I then scalar ha (hc t h) else 0
  have hp (t : ℝ) (ht : t ∈ I) : ⇑(P t) =ᵐ[volume.restrict (interior A)] u t := by
    simp only [P,dite_eq_left ht]
    exact scalar_ae _ _
  refine ⟨P,?_,hp⟩
  obtain ⟨D,hD⟩ := (hi.prod ha).exists_bound_of_continuousOn hu
  have hd : IntegrableOn (fun _ => (D+D)^2) (interior A) :=
    integrableOn_const (lt_of_le_of_lt (measure_mono interior_subset) ha.measure_lt_top).ne
  intro t ht
  have hv : ContinuousOn (fun s => ∫ x in interior A, ‖u s x-u t x‖^2) I := by
    refine continuousOn_of_dominated (F := fun s x => ‖u s x-u t x‖^2) ?_ ?_ hd ?_
    · intro s hs
      exact ((((hc s hs).sub (hc t ht)).norm.pow 2).mono interior_subset).aestronglyMeasurable
        isOpen_interior.measurableSet
    · intro s hs
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hD (s,x) ⟨hs,interior_subset hx⟩) (hD (t,x) ⟨ht,interior_subset hx⟩))) 2
    · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
      have hs : ContinuousOn (fun s => u s x) I := hu.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,interior_subset hx⟩)
      exact (hs.sub continuousOn_const).norm.pow 2
  have hlim : Tendsto (fun s => ∫ x in interior A, ‖u s x-u t x‖^2) (𝓝[I] t) (𝓝 0) := by
    simpa using (hv t ht).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [← Real.sqrt_zero]
  refine hlim.sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← sqrt_sq (norm_nonneg (P s-P t)),Lp.norm_sq_eq_integral_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P s) (P t),hp s hs,hp t ht] with x hx h₁ h₂
  rw [hx,Pi.sub_apply,h₁,h₂]

structure TimePacket (dom : Domain (interior A) Γ) (ρ C e : ℝ)
    (P : ℝ → Scalar (interior A)) (u : Flow) : Prop where
  cont : ContinuousOn P (Icc (e-ρ^2) e)
  represents : ∀ t ∈ Icc (e-ρ^2) e, ⇑(P t) =ᵐ[volume.restrict (interior A)] u t
  data : PacketBounds A ρ C e u
  physical : ∀ t ∈ Icc (e-ρ^2) e, PhysicalBounds dom ρ C (P t)
  fourth : ∀ t ∈ Icc (e-ρ^2) e, IntegrableOn (fun x => |P t x|^4) (interior A)
  normCont : ContinuousOn (fourthSq A u) (Icc (e-ρ^2) e)

namespace Tube
variable (T : Tube f A E δ)
include T

theorem time_packet (dom : Domain (interior A) Γ)
    (p : Profiles b a (f.flux Y) L) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ e : ℝ, ∀ u : Flow,
      ClassicalFlow A Y b e ρ u → BoundaryData f u a b e ρ →
      (∃ P : ℝ → Scalar (interior A), TimePacket dom ρ C e P u) ∧
      (∀ z : Scalar (interior A), Relocated A (u e) (M*ρ) z → PhysicalBounds dom ρ C z) := by
  obtain ⟨K,hK,hk⟩ := T.envelopes p hY
  obtain ⟨B,hB,hb⟩ := T.estimates p hY
  obtain ⟨D,_,hd⟩ := T.physical_bounds dom K hK
  obtain ⟨F,_,hf⟩ := T.moved_bounds dom K M hK
  let C := max B (max D F)
  have hc : B ≤ C := le_max_left _ _
  refine ⟨C,hB.trans hc,?_⟩
  filter_upwards [hb,hd,hf,Ioo_mem_nhdsGT T.depth] with ρ he hv hm hr
  intro e u hu hw
  have hp := hk ρ hr e u hu hw
  obtain ⟨P,hc',ha⟩ := time_scalar T.compact isCompact_Icc hu.cont
  refine ⟨⟨P,hc',ha,((he e u hu hw).mono hr.1 hc).toPacketBounds,?_,?_,
    fourthSq_continuous T.compact isCompact_Icc hu.cont⟩,?_⟩
  · intro t ht
    have hz : P t = scalar T.compact (hp t ht).cont :=
      Lp.ext ((ha t ht).trans (scalar_ae T.compact (hp t ht).cont).symm)
    rw [hz]
    exact (hv _ (hp t ht)).mono ((le_max_left _ _).trans (le_max_right _ _))
  · intro t ht
    refine ((((hp t ht).cont.abs.pow 4).integrableOn_compact T.compact).mono_set
      interior_subset).congr_fun_ae ?_
    filter_upwards [ha t ht] with x hx
    simp [hx]
  · intro z hz
    have ht : e ∈ Icc (e-ρ^2) e := ⟨sub_le_self _ (sq_nonneg _),le_rfl⟩
    exact (hm _ (hp e ht) z hz).mono ((le_max_right _ _).trans (le_max_right _ _))

end Tube
end SingleControl.Pulse.Cartesian
