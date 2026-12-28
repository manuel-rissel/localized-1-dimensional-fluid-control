module
public import SingleControl.ImpulseGeneralEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform estimates before and after the partial area-preserving jump -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
variable {L δ e ρ B C H₀ h : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {b : ℝ → ℝ} {u : Flow}

theorem time_packet (T : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ ∞ Y) (B M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ e b u,
      Source A Y B ρ e b u →
      (∀ P : ℝ → Scalar (interior A), (∀ t ∈ Icc (e-ρ^2) e,
        ⇑(P t) =ᵐ[volume.restrict (interior A)] u t) → TimePacket dom ρ C e P u) ∧
      (∀ z : Scalar (interior A), Relocated A (u e) (M*ρ) z → PhysicalBounds dom ρ C z) := by
  obtain ⟨K,hK,hk⟩ := envelopes T hY B
  obtain ⟨R,hR,hr⟩ := packet_bounds T hY B
  obtain ⟨D,_,hd⟩ := T.physical_bounds dom K hK
  obtain ⟨F,_,hf⟩ := T.moved_bounds dom K M hK
  let C := max R (max D F)
  have hc : R ≤ C := le_max_left _ _
  refine ⟨C,hR.trans hc,?_⟩
  filter_upwards [hr,hd,hf,Ioo_mem_nhdsGT T.depth] with ρ he hv hm hρ
  intro e b u s
  have hp := hk ρ hρ e b u s
  have hd := he e b u s
  constructor
  · intro P ha
    obtain ⟨Q,hQ,hq⟩ := time_scalar T.compact isCompact_Icc s.flow.cont
    have hP : ContinuousOn P (Icc (e-ρ^2) e) :=
      hQ.congr fun t ht => Lp.ext ((ha _ ht).trans (hq _ ht).symm)
    have hb : PacketBounds A ρ C e u :=
      ⟨fun t ht => (hd.mass t ht).trans hc,hd.integrable,hd.timeNorm.trans
        (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)),
        fun t ht ψ hs => (hd.energy t ht ψ hs).mono hρ.1 hc⟩
    refine ⟨hP,ha,hb,?_,?_,fourthSq_continuous T.compact isCompact_Icc s.flow.cont⟩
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

end SingleControl.ImpulseGeneral
