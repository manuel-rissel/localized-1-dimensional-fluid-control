module
public import SingleControl.ConeHeatState

/-! # The weak flux equation on arbitrary translated passive slots -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
open Planar.ArcControl SingleControl.Pulse SingleControl.Pulse.Cartesian
open Planar.WallData (read read_ae)
set_option maxHeartbeats 650000

variable {Ω Γ : Set Plane} {Y : Plane → Plane} {ζ : Plane → ℝ} {M : Scalar Ω →L[ℝ] H Ω}
  {z r : Scalar Ω} {D Y₀ : H Ω}
variable {s : Slot} {t : ℝ}

theorem interval_flux {P : ℝ → Scalar Ω} {A : ℝ → H Ω} {x y : ℝ}
    (hp : ContinuousOn P (Icc x y)) (ha : ContinuousOn A (Icc x y))
    (hd : ∀ t ∈ Ioo x y, ∀ q : TestSpace Ω,
      HasDerivAt (fun r => ⟪q.val,P r⟫_ℝ) ⟪testGrad Ω q,A t⟫_ℝ t) :
    IntervalFlux x y P A := by
  intro q t ht
  have hs : Icc x t ⊆ Icc x y := Icc_subset_Icc_right ht.2
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1 (ha.mono hs)
  have he : (∫ r in x..t, ⟪testGrad Ω q,A r⟫_ℝ) = ⟪testGrad Ω q,∫ r in x..t, A r⟫_ℝ :=
    (innerSL ℝ (testGrad Ω q)).intervalIntegral_comp_comm hi
  rw [inner_sub_right,← he]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (continuousOn_const.inner (hp.mono hs))
    (fun r hr => hd r ⟨hr.1,hr.2.trans_le ht.2⟩ q)
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 (continuousOn_const.inner (ha.mono hs)))

theorem Field.term_eq (a : Field M Y)
    (hy : ⇑Y₀ =ᵐ[volume.restrict Ω] fun x => vector (Y x)) (z : Scalar Ω) :
    Flux.term z Y₀ = M z := by
  have he : ⇑(M z) =ᵐ[volume.restrict Ω] fun x => z x • Y₀ x := by
    filter_upwards [a.acts z,hy] with x hx hy'
    rw [hx,hy']
  have hp : Flux.Product z Y₀ := (Lp.memLp (M z)).ae_eq he
  exact Lp.ext (hp.ae.trans he.symm)

def pulse (s : Slot) := signal s.shape s.A s.r
def since (s : Slot) (t : ℝ) := t - (s.stop - s.r^2)

lemma pulse_since (s : Slot) (t : ℝ) : pulse s (since s t) = s.signal t :=
  signal_shift s.pos s.shape s.A t s.stop

lemma since_in (ht : t ∈ Flux.times s.stop s.r) : since s t ∈ Icc 0 (s.r^2) := elapsed_mem ht

lemma since_open (ht : t ∈ s.window) : since s t ∈ Ioo 0 (s.r^2) := elapsed_mem' ht

namespace Lifted
variable (a : Lifted Ω (s.r^2) M Y (pulse s) ζ) (h : Domain Ω Γ) (hζ : ContDiff ℝ ∞ ζ)

def Q (t : ℝ) := a.state h hζ (since s t)
def L (t : ℝ) := a.gradState h hζ (since s t)

theorem cont_Q : ContinuousOn (a.Q h hζ) (Flux.times s.stop s.r) :=
  (a.state_cont h hζ (signal_smooth s.valid s.A s.r).continuous).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => since_in (s := s) ht)

theorem cont_L : ContinuousOn (a.L h hζ) (Flux.times s.stop s.r) :=
  (a.gradState_cont h hζ (signal_smooth s.valid s.A s.r).continuous).comp
    (continuous_id.sub continuous_const).continuousOn (fun _ ht => since_in (s := s) ht)

theorem Q_ae (ht : t ∈ Flux.times s.stop s.r) :
    ⇑(a.Q h hζ t) =ᵐ[volume.restrict Ω] elapsed s.stop s.r a.value t :=
  a.state_ae h hζ (since_in (s := s) ht)

theorem L_ae (ht : t ∈ s.window) :
    ⇑(a.L h hζ t) =ᵐ[volume.restrict Ω] Spatial.gradient (elapsed s.stop s.r a.value t) :=
  a.gradState_ae h hζ (since_open ht)

theorem passive_flux (ha : Field M Y)
    (hy : ⇑Y₀ =ᵐ[volume.restrict Ω] fun x => vector (Y x)) :
    PassiveFlux s (a.Q h hζ) (Flux.passive s (a.Q h hζ) Y₀ - a.L h hζ) := by
  have hc : ContinuousOn (Flux.passive s (a.Q h hζ) Y₀ - a.L h hζ) (Flux.times s.stop s.r) := by
    have he : Flux.passive s (a.Q h hζ) Y₀ = fun t => s.signal t • M (a.Q h hζ t) :=
      funext fun t => congrArg (s.signal t • ·) (ha.term_eq hy _)
    rw [he]
    exact (s.smooth.continuous.continuousOn.smul
      (M.continuous.comp_continuousOn (a.cont_Q h hζ))).sub (a.cont_L h hζ)
  refine ⟨?_,interval_flux (a.cont_Q h hζ) hc ?_,hc.memLp_of_subset_isCompact
    isCompact_Icc measurableSet_Icc (Subset.refl _)⟩
  · rw [Q,since,sub_self]
    exact a.state_zero h hζ (signal_off s.valid s.A s.r).eq_of_nhds
  · intro t ht q
    have hu := since_open (s := s) ht
    have hd : HasDerivAt (a.state h hζ)
        (a.p.v (since s t) + deriv (pulse s) (since s t) • read h hζ.continuous) (since s t) :=
      (a.p.time _ hu).add ((((signal_smooth s.valid s.A s.r).differentiable
        (by simp) (since s t)).hasDerivAt).smul_const _)
    have hr := (innerSL ℝ q.val).hasFDerivAt.comp_hasDerivAt t
      (hd.scomp t ((hasDerivAt_id' t).sub_const (s.stop-s.r^2)))
    refine hr.congr_deriv ?_
    rw [one_smul,innerSL_apply_apply,a.test_rate h hζ ha (Ioo_subset_Icc_self hu) q,
      pulse_since,Pi.sub_apply,Flux.passive,ha.term_eq hy]
    rfl

end Lifted

end SingleControl.Cone.Passive
