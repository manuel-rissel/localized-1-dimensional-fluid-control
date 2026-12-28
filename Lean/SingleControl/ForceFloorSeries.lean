module
public import SingleControl.ForceFloorWeak
public import SingleControl.ForceFloorResidual

/-! # Universal terminal pulses of fixed norm -/

@[expose] public noncomputable section
namespace SingleControl.ForceFloor
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

structure Pulse (Ω : Set Plane) (ν T : ℝ) where
  δ : ℝ
  small : δ ∈ Ioo 0 T
  y : X Ω
  unit : ‖curl Ω y‖ = 1
  motion : EnergyVelocity Ω ν δ (val Ω y) (fun _ => 0)
  path : CurlPath motion
  loss : ‖path.z δ‖^2 < 1

namespace Pulse

def exit (P : Pulse Ω ν T) := ‖P.path.z P.δ‖^2

def amplitude (P : Pulse Ω ν T) (R : ℝ) := R / Real.sqrt (2*ν*(1-P.exit))

def localForce (P : Pulse Ω ν T) (R : ℝ) := kick ν P.δ (P.amplitude R) P.path.G

theorem local_mem (P : Pulse Ω ν T) (R : ℝ) :
    MemLp (P.localForce R) 2 (volume.restrict (Icc 0 P.δ)) :=
  kick_mem P.path.dissipation _ _

theorem local_cost (dom : Domain Ω Γ) (hν : 0 < ν) (P : Pulse Ω ν T) (R : ℝ) :
    (∫ t in Icc 0 P.δ, ‖P.localForce R t‖^2) = R^2 := by
  have hx : 0 < 1 - P.exit := sub_pos.mpr P.loss
  have he := decay dom P.small.1.le P.path
  rw [P.unit,one_pow] at he
  change 1 - P.exit = _ at he
  rw [localForce,kick_integral P.small.1.le, amplitude,mul_pow,div_pow,
    Real.sq_sqrt (by positivity)]
  calc
    _ = R^2 * (2*ν * (∫ t in Icc 0 P.δ, ‖P.path.G t‖^2)) / (1 - P.exit) := by
      field_simp
    _ = R^2 := by rw [← he,mul_div_cancel_right₀ _ hx.ne']

end Pulse

structure Series (Ω : Set Plane) (ν T : ℝ) where
  P : ℕ → Pulse Ω ν T
  short : Tendsto (fun n => (P n).δ) atTop (𝓝 0)
  damped : Tendsto (fun n => (P n).exit) atTop (𝓝 0)
  weak : ∀ p : Scalar Ω →L[ℝ] ℝ, Tendsto (fun n => p (curl Ω (P n).y)) atTop (𝓝 (p 0))
  size : Tendsto (fun n => ‖(P n).y‖^2) atTop (𝓝 1)

theorem Series.amplitudes (L : Series Ω ν T) (hν : 0 < ν) (R : ℝ) :
    Tendsto (fun n => (L.P n).amplitude R) atTop (𝓝 (R / Real.sqrt (2*ν))) := by
  have h : Tendsto (fun n => 2*ν * (1 - (L.P n).exit)) atTop (𝓝 (2*ν)) := by
    simpa using (tendsto_const_nhds (x := 2*ν)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub L.damped)
  exact tendsto_const_nhds.div h.sqrt (by positivity)

theorem makePulse (dom : Domain Ω Γ) (hν : 0 < ν) {δ ε : ℝ} (hδ : δ ∈ Ioo 0 T)
    (hε : ε < 1) (y : X Ω) (hy : ‖curl Ω y‖ = 1)
    (hk : ‖val Ω y‖^2/ν/δ ≤ ε) :
    ∃ P : Pulse Ω ν T, P.y = y ∧ P.δ = δ ∧ P.exit ≤ ε := by
  have hm : MemLp (fun _ => (0:H Ω)) 2 (volume.restrict (Icc 0 δ)) := memLp_const _
  obtain ⟨a⟩ := dom.exists_energy_velocity hδ.1 hν _ (val_mem Ω y) _ hm
  obtain ⟨p⟩ := dom.strong_evolution hν _ hδ.1 y _ hm a
  obtain ⟨v,hv⟩ := p.strong δ (right_mem_Icc.mpr hδ.1.le)
  have hb := Reset.delayed_bound dom hν hδ.1 hm a v hv
  rw [p.value δ (right_mem_Icc.mpr hδ.1.le) v hv] at hb
  simp [Reset.cost] at hb
  exact ⟨⟨δ,hδ,y,hy,a,p,(hb.trans hk).trans_lt hε⟩,rfl,rfl,hb.trans hk⟩

theorem series (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 < T) :
    Nonempty (Series Ω ν T) := by
  obtain ⟨w,hw,hj,hwk,hv⟩ := concentrated dom
  let ε (n : ℕ) := (1 / (n+1 : ℝ)) / 2
  have he (n : ℕ) : ε n ∈ Ioo (0:ℝ) 1 := by
    constructor
    · unfold ε; positivity
    · have h : (1:ℝ) / (n+1 : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
      unfold ε
      linarith
  have ht : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  let δ n := T * ε n
  have hd (n : ℕ) : δ n ∈ Ioo 0 T :=
    ⟨mul_pos hT (he n).1,mul_lt_of_lt_one_right hT (he n).2⟩
  have hl : Tendsto (fun n => ‖val Ω (w n)‖^2) atTop (𝓝 0) := by
    simpa using hv.norm.pow 2
  have hs (n : ℕ) : ∃ k ≥ n, ‖val Ω (w k)‖^2 / ν / δ n ≤ ε n := by
    have h := (hl.div_const ν).div_const (δ n)
    rw [zero_div,zero_div] at h
    exact ((eventually_ge_atTop n).and (h.eventually (ge_mem_nhds (he n).1))).exists
  choose k hk hk' using hs
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  choose P hy hd' hex using fun n => makePulse dom hν (hd n) (he n).2 _ (hw (k n)) (hk' n)
  refine ⟨P,?_,squeeze_zero (fun _ => sq_nonneg _) hex ht,?_,?_⟩
  · simp_rw [hd']
    simpa only [mul_zero] using (tendsto_const_nhds (x := T)).mul ht
  · intro p
    simp_rw [hy]
    exact (hwk p).comp hkt
  · simp_rw [hy,hj]
    simpa only [zero_add, Function.comp_apply] using (hl.comp hkt).add_const 1

end SingleControl.ForceFloor
