module
public import SingleControl.CalibrationEnvelope
public import SingleControl.PulseL2Time
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Simultaneous L²-time and jump estimates for nonzero-mass preparations -/

@[expose] public noncomputable section
namespace SingleControl.Calibration
open Set Filter Topology MeasureTheory Real LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open SingleControl.Pulse
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 800000
variable {L δ s d : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {u : Plane → Vec} {ξ : Plane → ℝ} {j : H1 Ω}

variable {b : ℝ → ℝ} {r t z R K M : ℝ}
  {ι : Type} [Fintype ι] {B ρ ℓ e : ℝ}
  {a : ι → ℝ → ℝ} {v : ι → ℝ} {θ : ℝ} {p : Preparation b}
  {Y : Plane → Plane} {W : Flow} {S D : Set Plane} {F : Plane → Plane}

theorem time_packet (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ {e : ℝ} {W : Flow},
      ContinuousOn (Function.uncurry W) (Icc (e-ρ^2) e ×ˢ A) →
      (∀ t ∈ Icc (e-ρ^2) e, Envelope f A E δ ρ B (W t)) →
      ∃ P : ℝ → Scalar (interior A), TimePacket h ρ C e P W := by
  obtain ⟨M,hM,hm⟩ := tube.mass_bound B hB
  obtain ⟨N,_,hn⟩ := tube.energy_bound B hB
  obtain ⟨D,_,hd⟩ := tube.physical_bounds h B hB
  let C := max M (max (√√(B^3*M)) (max N D))
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  filter_upwards [hn,hd,Ioo_mem_nhdsGT tube.depth] with ρ he hv hr
  intro e W hu hp
  obtain ⟨P,hc,ha⟩ := time_scalar tube.compact isCompact_Icc hu
  have hh (t : ℝ) (ht : t ∈ Icc (e-ρ^2) e) := hm ρ hr (W t) (hp t ht)
  have hf := fourthSq_continuous tube.compact isCompact_Icc hu
  refine ⟨P,hc,ha,⟨fun t ht => (hh t ht).1.trans (le_max_left _ _),
    hf.integrableOn_compact isCompact_Icc,
    (fourth_time hr.1 hB hM (fun t ht => (hh t ht).2)).trans ?_,?_⟩,?_,?_,hf⟩
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sqrt_nonneg _)
  · intro t ht ψ hs
    exact (he _ _ (hp t ht) hs).mono hr.1
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro t ht
    have hz : P t = scalar tube.compact (hp t ht).cont :=
      Lp.ext ((ha t ht).trans (scalar_ae tube.compact (hp t ht).cont).symm)
    rw [hz]
    exact (hv _ (hp t ht)).mono
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro t ht
    refine ((((hp t ht).cont.abs.pow 4).integrableOn_compact tube.compact).mono_set
      interior_subset).congr_fun_ae ?_
    filter_upwards [ha t ht] with x hx
    simp [hx]

theorem packet_estimates (tube : Tube f A E δ) (h : Domain (interior A) Γ)
    (hB : 0 ≤ B) (hθ : 0 < θ) (M : ℝ) :
    ∃ C ≥ 0, ∃ N ≥ 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ {ι : Type} [Fintype ι] {ℓ K e : ℝ} {v : ι → ℝ} {a : ι → ℝ → ℝ}
        {b : ℝ → ℝ} {p : Preparation b} {Y : Plane → Plane} {W : Flow},
      Packet f A E δ Y p B K θ ℓ ρ e v a W →
      (∃ P : ℝ → Scalar (interior A), TimePacket h ρ C e P W) ∧
      ∀ {S D : Set Plane} {F : Plane → Plane} {q z : Scalar (interior A)} {d : ℝ},
      Moves A S F ℓ M → Motion.Step (interior A) S D F d → Motion.Moves S D F q z →
      ⇑q =ᵐ[volume.restrict (interior A)] W e → PhysicalBounds h ρ N z := by
  have he : 0 ≤ envelope B := by unfold envelope; positivity
  obtain ⟨C,hC,hc⟩ := time_packet tube h _ he
  obtain ⟨N,hN,hn⟩ := shifted_physical tube h _ (M/θ^6) he
  refine ⟨C,hC,N,hN,?_⟩
  filter_upwards [hc,hn] with ρ ht hb
  intro ι _ ℓ K e v a b p Y W P
  refine ⟨ht P.passive.cont (fun _ h => P.enveloped h),?_⟩
  intro S D F q z d m st hz hq
  have hs : Motion.Step (interior A) S D F (M/θ^6*ρ) := by
    refine { st with small := ?_ }
    intro x hx
    rw [dist_comm,dist_eq_norm,P.radius,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact m.bound _ hx
  exact hb (P.enveloped (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))) hq hs hz

end SingleControl.Calibration
