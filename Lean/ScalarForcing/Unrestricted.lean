module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Regular
public import ControlFoundations.TotalForceRegularity
public import ControlFoundations.ForcedMean
public import FlowAnalysis.NormalizedLocalizedBump
public import FlowAnalysis.PeriodFourier

/-!
# Three localized inputs for arbitrary endpoint means

The first half of the final window corrects the two coordinates of the
spatial average by means of two fixed coordinate fields. The second half
is reserved for the original scalar control. The theorem allows every
smooth normalized bump in the control region and proves its existence.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory Registry FlowAnalysis
open ForcedMean (integrable_mean integral_mean_apply real_mean meanCLM meanCLM_apply)
open EnergyComparison (prescribed_add_profile)

set_option maxHeartbeats 750000
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- A unit-mass bump for the probability Haar measure on the physical torus. -/
def UnitBump (ω : Set Torus) (b : C(Torus, ℝ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (scalarLift b) ∧ tsupport b ⊆ ω ∧ HasCompactSupport b ∧
    (∫ q, b q ∂haar) = 1

theorem exists_unit_bump {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ b, UnitBump ω b := by
  let σ := PeriodGeometry.torusScale period_pos
  have hopen : IsOpen (σ ⁻¹' ω) := hω.preimage σ.continuous
  have hne' : (σ ⁻¹' ω).Nonempty := by
    obtain ⟨q,hq⟩ := hne
    exact ⟨σ.symm q, by simpa only [mem_preimage,σ.apply_symm_apply] using hq⟩
  let d := NormalizedLocalizedBump.ofOpen hopen hne'
  let b : C(Torus,ℝ) := d.value.comp ⟨σ.symm,σ.symm.continuous⟩
  refine ⟨b,?_,?_,HasCompactSupport.of_compactSpace b,?_⟩
  · have he : scalarLift b =
        NormalizedLocalizedBump.lift d ∘ (fun p : Plane => period⁻¹ • p) := by
      funext p
      change d.value ((PeriodGeometry.torusScale period_pos).symm
        (PeriodGeometry.toTorus period p)) = _
      rw [PeriodGeometry.torusScale_symm_toTorus]
      rfl
    rw [he]
    exact (NormalizedLocalizedBump.lift_contDiff d).comp (by fun_prop)
  · have hsub : tsupport b ⊆ σ.symm ⁻¹' tsupport d.value := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage σ.symm.continuous)
      intro q hq
      exact subset_tsupport d.value hq
    intro q hq
    have hm : σ (σ.symm q) ∈ ω := d.localized (hsub hq)
    rwa [σ.apply_symm_apply] at hm
  · refine (PeriodFourier.integral_scale period_pos b).symm.trans ?_
    have he : (fun q => b (σ q)) = d.value := by
      funext q
      change d.value (σ.symm (σ q)) = _
      rw [σ.symm_apply_apply]
    change (∫ q, b (σ q)) = 1
    rw [he]
    exact d.normalized

/-- The spatial force b times a constant vector. -/
def meanProfile (b : C(Torus,ℝ)) (v : Plane) : C(Torus,Plane) :=
  ⟨fun q => b q • v, b.continuous.smul continuous_const⟩

variable {ω : Set Torus} {b : C(Torus,ℝ)} {ν T δ : ℝ} {r : ℕ}
    {f : ℝ → L2} {x y : L2}

theorem meanProfile_smooth (hb : UnitBump ω b) (v : Plane) :
    IsSmooth (meanProfile b v) := hb.1.smul contDiff_const

theorem meanProfile_local (hb : UnitBump ω b) (v : Plane) :
    tsupport (meanProfile b v) ⊆ ω := by
  refine Subset.trans (closure_mono ?_) hb.2.1
  intro q hq h
  exact hq (show b q • v = 0 by rw [h,zero_smul])

theorem meanProfile_mean (hb : UnitBump ω b) (v : Plane) :
    (∫ q, meanProfile b v q ∂haar) = v := by
  change (∫ q, b q • v ∂haar) = v
  rw [integral_smul_const,hb.2.2.2,one_smul]

theorem meanProfile_components (b : C(Torus,ℝ)) (v : Plane) (t : ℝ) :
    t • toL2 (meanProfile b v) =
      (t * v.1) • toL2 (meanProfile b (1,0)) +
      (t * v.2) • toL2 (meanProfile b (0,1)) := by
  have he : meanProfile b v = v.1 • meanProfile b (1,0) + v.2 • meanProfile b (0,1) := by
    ext q <;> simp [meanProfile,mul_comm]
  rw [he,SmoothObservables.toL2_add,SmoothObservables.toL2_smul,SmoothObservables.toL2_smul,
    smul_add,smul_smul,smul_smul]

/-- A smooth unit-integral temporal pulse, confined to the first half of
the final control window. -/
theorem temporal_bump (hδ : 0 < δ) (hlt : δ < T) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) γ ∧ HasCompactSupport γ ∧
      tsupport γ ⊆ Ioo (T-δ) (T-δ/2) ∧ (∫ t in (0:ℝ)..T, γ t) = 1 := by
  let t₀ := T - 3*δ/4
  let g : ContDiffBump t₀ := ⟨δ/16,δ/8,by positivity,by linarith⟩
  have hs : tsupport (g.normed volume) ⊆ Ioo (T-δ) (T-δ/2) := by
    rw [g.tsupport_normed_eq]
    intro t ht
    have h : |t-t₀| ≤ δ/8 := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,g] using ht
    unfold t₀ at h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith
  refine ⟨g.normed volume,g.contDiff_normed,g.hasCompactSupport_normed,hs,?_⟩
  refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).trans g.integral_normed
  intro t ht
  have h := hs (subset_tsupport _ ht)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem mean_defect (hT : 0 < T) (hf : PrescribedForce r T f)
    (hx : Velocity x) (hy : Velocity y) :
    ∃ v : Plane, mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) +
      fun i => (component v i : ℂ) := by
  let d := fun i => (mean y i).re - (mean x i).re - ∫ t in (0:ℝ)..T, (mean (f t) i).re
  refine ⟨(d 0,d 1),?_⟩
  funext i
  have he : component (d 0,d 1) i = d i := by fin_cases i <;> rfl
  rw [Pi.add_apply,Pi.add_apply,he,integral_mean_apply hf i (right_mem_Icc.mpr hT.le)]
  unfold d
  rw [Complex.ofReal_sub,Complex.ofReal_sub,real_mean hy.1 i,real_mean hx.1 i]
  abel

theorem integrated_mean (hT : 0 < T) (hf : PrescribedForce r T f)
    (hb : UnitBump ω b) (v : Plane) {γ : ℝ → ℝ}
    (hγ : Continuous γ) (hγ' : (∫ t in (0:ℝ)..T, γ t) = 1) :
    (∫ t in (0:ℝ)..T, mean (f t + γ t • toL2 (meanProfile b v))) =
    (∫ t in (0:ℝ)..T, mean (f t)) + fun i => (component v i : ℂ) := by
  let z := toL2 (meanProfile b v)
  have hz : mean z = fun i => (component v i : ℂ) := by
    funext i
    rw [show z = toL2 (meanProfile b v) from rfl,Momentum.mean_toL2,meanProfile_mean hb]
  have he (t : ℝ) : mean (f t + γ t • z) = mean (f t) + γ t • mean z := by
    simp only [← meanCLM_apply,map_add,map_smul]
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (integrable_mean hf.1)
  have hj : IntervalIntegrable (fun t => γ t • mean z) volume 0 T :=
    (hγ.smul continuous_const).intervalIntegrable _ _
  change (∫ t in (0:ℝ)..T, mean (f t + γ t • z)) = _
  simp_rw [he]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_smul_const,
    hγ',one_smul,hz]

/-- A smooth control on an open interval. -/
def InWindow (a c : ℝ) (γ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ HasCompactSupport γ ∧ tsupport γ ⊆ Ioo a c

/-- First adjust both mean coordinates. Apply the fixed solenoidal
control in the second half of the window. There is no mean compatibility
hypothesis on either endpoint. -/
def ThreeInputs (W : C(Torus,Plane)) (b : C(Torus,ℝ)) : Prop :=
  ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
    ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ α β₁ β₂ : ℝ → ℝ, InWindow (T-δ/2) T α ∧
      InWindow (T-δ) (T-δ/2) β₁ ∧ InWindow (T-δ) (T-δ/2) β₂ ∧
      ∃ u : ℝ → L2, FullSolution ν T r x
        (fun t => f t + α t • toL2 W +
          β₁ t • toL2 (meanProfile b (1,0)) + β₂ t • toL2 (meanProfile b (0,1))) u ∧
          Terminal r ε E (u T) y

theorem three_inputs {W : C(Torus,Plane)} (hW : IsProfile ω W) (hctrl : Controls W)
    (hb : UnitBump ω b) : ThreeInputs W b := by
  intro ν T hν hT r f hf x y hx hy hr ε hε E hE δ hd hlt
  obtain ⟨v,hv⟩ := mean_defect hT hf hx hy
  obtain ⟨γ,hγ,hk,hs,hi⟩ := temporal_bump hd hlt
  let g := fun t => f t + γ t • toL2 (meanProfile b v)
  have hg : PrescribedForce r T g := prescribed_add_profile hf (meanProfile_smooth hb v) hγ.continuous
  have hm : mean y = mean x + (∫ t in (0:ℝ)..T, mean (g t)) := by
    unfold g
    rw [integrated_mean hT hf hb v hγ.continuous hi,← add_assoc]
    exact hv
  obtain ⟨α,hα,hαk,hαs,u,hu,ht⟩ :=
    hctrl ν T hν hT r g hg x y hx hy hr hm ε hε E hE (δ/2) (by positivity) (by linarith)
  have hβ (c : ℝ) : InWindow (T-δ) (T-δ/2) (fun t => γ t * c) :=
    ⟨hγ.mul contDiff_const,hk.mul_right,tsupport_mul_subset_left.trans hs⟩
  refine ⟨α,_,_,⟨hα,hαk,hαs⟩,hβ v.1,hβ v.2,u,?_,ht⟩
  have htotal := prescribed_add_profile hg hW.1 hα.continuous
  have hfull := full_solution hν hT htotal hu
  suffices (fun t => f t + α t • toL2 W +
      (γ t * v.1) • toL2 (meanProfile b (1,0)) + (γ t * v.2) • toL2 (meanProfile b (0,1))) =
      (fun t => g t + α t • toL2 W) by rw [this]; exact hfull
  funext t
  dsimp only [g]
  rw [meanProfile_components b v (γ t)]
  abel

/-- A normalized bump exists, and any such choice works with the same W. -/
def UnrestrictedStatement (ω : Set Torus) : Prop :=
  (∃ b, UnitBump ω b) ∧
    ∃ W : C(Torus,Plane), IsProfile ω W ∧ Controls W ∧
      ∀ b, UnitBump ω b →
        (∀ v : Plane, IsSmooth (meanProfile b v) ∧ tsupport (meanProfile b v) ⊆ ω ∧
          (∫ q, meanProfile b v q ∂haar) = v) ∧ ThreeInputs W b

theorem unrestricted_of_statement {ω : Set Torus} (hω : IsOpen ω) (hne : ω.Nonempty)
    (h : Statement ω) : UnrestrictedStatement ω := by
  obtain ⟨W,hW,hctrl⟩ := h
  exact ⟨exists_unit_bump hω hne,W,hW,hctrl,fun _ hb =>
    ⟨fun v => ⟨meanProfile_smooth hb v,meanProfile_local hb v,meanProfile_mean hb v⟩,
      three_inputs hW hctrl hb⟩⟩

end ControlFoundations.ScalarForcing
