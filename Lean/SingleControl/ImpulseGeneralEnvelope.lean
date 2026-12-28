module
public import SingleControl.ImpulseGeneralSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exponential decay and velocity estimates with arbitrary wall input -/

@[expose] public noncomputable section
namespace SingleControl.ImpulseGeneral
open Set Real Filter Topology MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Pulse.Cylinder
open scoped ContDiff InnerProductSpace
variable {L δ e ρ B C H₀ h : ℝ} {A E Ω Γ : Set Plane} {f : Frame L}
  {Y : Plane → Plane} {b : ℝ → ℝ} {u : Flow}

theorem envelopes (T : Tube f A E δ) (hY : ContDiff ℝ ∞ Y) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ρ ∈ Ioo 0 δ, ∀ e b u, Source A Y B ρ e b u →
    ∀ t ∈ Icc (e-ρ^2) e, Envelope f A E δ ρ K (u t) := by
  obtain ⟨R,hR,he⟩ := f.bound_total T.depth hY T.regular
  let M := max B R
  have hM : 0 ≤ M := hR.trans (le_max_right _ _)
  let K := 2*(M+M^2)*exp (M+M^2+1)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hK,fun ρ hρ e b u s => ?_⟩
  have hp := (s.mono hρ.1 (le_max_left B R)).cylinder T hρ hM hY
    (fun x d hd => (he x d hd).trans (le_max_right B R))
  have hc (t : ℝ) (ht : t ∈ Icc (e-ρ^2) e) (x d : ℝ) (hd : d ∈ Icc 0 δ) :
      |u t (f.chart x d)| ≤ K * exp (-(d/ρ)) / ρ := by
    have hr := hρ.1
    have ht' : phase e ρ t ∈ Icc (0:ℝ) 1 := by
      unfold phase
      constructor <;> field_simp <;> linarith [ht.1,ht.2]
    have ha := hp.decay ht' x (div_nonneg hd.1 hr.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd.2 hr.le) (by norm_num))
    have hh : clock e ρ (phase e ρ t) = t := by unfold clock phase; field_simp; ring
    rw [scaled,hh,mul_div_cancel₀ d hr.ne',Frame.pull,abs_mul,abs_of_pos hr,mul_comm ρ] at ha
    exact (le_div_iff₀ hr).mpr ha
  intro t ht
  refine ⟨hρ.1,hK,s.flow.cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,hx⟩),hc t ht,fun x hx => ?_⟩
  have hr := hρ.1
  refine (s.flow.restrict T.core_subset).bound T.core (by positivity) ?_ ht hx
  intro q hq y hy
  obtain ⟨z,rfl⟩ := T.core_wall hy
  exact hc q hq z δ ⟨T.depth.le,le_rfl⟩

theorem packet_bounds (T : Tube f A E δ) (hY : ContDiff ℝ ∞ Y) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ e b u,
      Source A Y B ρ e b u → PacketBounds A ρ C e u := by
  obtain ⟨K,hK,hk⟩ := envelopes T hY B
  obtain ⟨M,hM,hm⟩ := T.mass_bound K hK
  obtain ⟨D,hD,hd⟩ := T.energy_bound K hK
  let C := max M (max (√√(K^3*M)) D)
  refine ⟨C,hM.trans (le_max_left _ _),?_⟩
  filter_upwards [hd,Ioo_mem_nhdsGT T.depth] with ρ he hρ
  intro e b u s
  have hp := hk ρ hρ e b u s
  have h (t : ℝ) (ht : t ∈ Icc (e-ρ^2) e) := hm ρ hρ (u t) (hp t ht)
  refine ⟨fun t ht => (h t ht).1.trans (le_max_left _ _),
    (fourthSq_continuous T.compact isCompact_Icc s.flow.cont).integrableOn_compact isCompact_Icc,
    (fourth_time hρ.1 hK hM (fun t ht => (h t ht).2)).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sqrt_nonneg _)
  · intro t ht ψ hs
    exact (he _ _ (hp t ht) hs).mono hρ.1 ((le_max_right _ _).trans (le_max_right _ _))

end SingleControl.ImpulseGeneral
