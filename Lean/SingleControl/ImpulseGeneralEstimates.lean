module
public import SingleControl.ImpulseGeneralRaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The uniform slot bounds at all sufficiently fine meshes -/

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

theorem signal_budget {s : Slot} {b : ℝ → ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |unitSignal s b t| ≤ B) :
    (∫ t in Flux.times s.stop s.r, ‖b t‖) ≤ B*s.r := by
  have hr := s.pos
  have hp : ∀ t ∈ Flux.times s.stop s.r, ‖‖b t‖‖ ≤ B/s.r := by
    intro t ht
    have hh : phase s.stop s.r t ∈ Icc (0:ℝ) 1 := by
      unfold phase
      constructor <;> field_simp <;> linarith [ht.1,ht.2]
    have hv := hb _ hh
    have hc : clock s.stop s.r (phase s.stop s.r t) = t := by unfold clock phase; field_simp; ring
    rw [unitSignal,hc,abs_mul,abs_of_pos hr,mul_comm] at hv
    rw [norm_norm,Real.norm_eq_abs]
    exact (le_div_iff₀ hr).mpr hv
  have he := norm_setIntegral_le_of_norm_le_const (f := fun t => ‖b t‖)
    (s := Flux.times s.stop s.r) (μ := volume) isCompact_Icc.measure_lt_top hp
  rw [Real.norm_eq_abs,Flux.duration] at he
  exact (le_abs_self _).trans (he.trans_eq (by field_simp))

theorem enlarge {ρ e : ℝ} {Q : ℝ → Scalar (interior A)} {u : Flow}
    (p : TimePacket dom ρ B e Q u) (hr : 0 < ρ) (hb : B ≤ C) :
    TimePacket dom ρ C e Q u :=
  ⟨p.cont,p.represents,⟨fun t ht => (p.data.mass t ht).trans hb,p.data.integrable,
    p.data.timeNorm.trans (mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)),
    fun t ht ψ hs => (p.data.energy t ht ψ hs).mono hr hb⟩,
    fun t ht => (p.physical t ht).mono hb,p.fourth,p.normCont⟩

structure Estimates (r : Raw dom Y V₀ T γ h B p l G P) (C : ℝ) : Prop where
  width : B ≤ C
  small : C*h ≤ 1
  budget : ∀ i, (∫ t in Flux.times (p i).stop (p i).r, ‖r.σ i t‖) ≤ C*h
  packet : ∀ i, TimePacket dom (p i).r C (p i).stop (r.Q i) (r.flow i)
  moved : ∀ i, PhysicalBounds dom (p i).r C (r.incoming i)
  displacement : ∀ i, ‖recover dom (r.moved i - r.old i)‖ ≤ C*h*‖r.old i‖

def Rule (dom : Domain (interior A) Γ) (Y : Plane → Plane) (B h C : ℝ) :=
  ∀ (s : Slot), s.r ≤ B*h → ∀ b u, Source A Y B s.r s.stop b u →
    (∀ Q : ℝ → Scalar (interior A), (∀ t ∈ Flux.times s.stop s.r,
       ⇑(Q t) =ᵐ[volume.restrict (interior A)] u t) → TimePacket dom s.r C s.stop Q u) ∧
    ∀ (old moved incoming : Scalar (interior A)),
      Passage A B h s.r old moved incoming (u s.stop) →
      PhysicalBounds dom s.r C incoming ∧ ‖recover dom (moved-old)‖ ≤ C*h*‖old‖

theorem rule (tube : Tube f A E δ) (dom : Domain (interior A) Γ)
    (hY : ContDiff ℝ ∞ Y) (hB : 0 < B) :
    ∃ C ≥ B, B^2 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, C*h ≤ 1 ∧ Rule dom Y B h C := by
  obtain ⟨N,_,hn⟩ := time_packet tube dom hY B (B^2)
  obtain ⟨D,_,hd⟩ := Motion.velocity_displacement tube dom
  let C := max B (max (B^2) (max N (D*B)))
  have hc : B ≤ C := le_max_left _ _
  have h₁ : B^2 ≤ C := le_max_of_le_right (le_max_left _ _)
  have h₂ : N ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : D*B ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun h : ℝ => B*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul B,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hB hh
  have hc' : Tendsto (fun h : ℝ => C*h) (𝓝[>] 0) (𝓝 0) := by simpa using ht.const_mul C
  refine ⟨C,hc,h₁,?_⟩
  filter_upwards [hm.eventually hd,hm.eventually (Ioo_mem_nhdsGT hε),
    hc'.eventually (gt_mem_nhds zero_lt_one)] with h hD hN hs
  refine ⟨hs.le,?_⟩
  intro s hr b u hs
  have hw := he (show s.r ∈ Ioo 0 ε from ⟨s.pos,hr.trans_lt hN.2⟩) _ _ _ hs
  refine ⟨fun Q hQ => enlarge (hw.1 Q hQ) s.pos h₂,fun old moved incoming a => ?_⟩
  refine ⟨(hw.2 _ (a.relocated s.pos hB.le)).mono h₂,?_⟩
  have hv := hD _ _ _ a.step a.thin _ _ a.old_move
  rw [← mul_assoc D] at hv
  have hh := (mul_pos_iff_of_pos_left hB).mp (s.pos.trans_le hr)
  exact hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ hh.le) (norm_nonneg _))

theorem Rule.estimates (a : Rule dom Y B h C) (hc : B ≤ C) (h₁ : B^2 ≤ C)
    (hs : C*h ≤ 1) (r : Raw dom Y V₀ T γ h B p l G P) : Estimates r C := by
  have hw (i) := a (p i) (r.radius i) _ _ (r.path i)
  have hB := r.bg.positive
  refine ⟨hc,hs,?_,?_,?_,?_⟩
  · intro i
    exact (signal_budget (r.path i).drift).trans ((mul_le_mul_of_nonneg_left
      (r.radius i) hB).trans ((show B*(B*h) = B^2*h by ring).trans_le
        (mul_le_mul_of_nonneg_right h₁ r.schedule.step.le)))
  · exact fun i => (hw i).1 (r.Q i) (r.represents i)
  · exact fun i => ((hw i).2 _ _ _ (r.motion i)).1
  · exact fun i => ((hw i).2 _ _ _ (r.motion i)).2

end SingleControl.ImpulseGeneral
