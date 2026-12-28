module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.SymBump
public import ScalarForcing.TorqueDef
public import ControlFoundations.DistributionLocal

/-!
# Reflection and the diagonal torque

The reflection S(x,y) = (x,-y) acts on velocities by U ↦ S ∘ U ∘ S.
The curl changes sign, and the divergence and spatial mean remain zero.
Uniqueness in the periodic Biot–Savart problem thus gives the opposite
parities of a scalar vorticity and its velocity under reflection.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory FlowAnalysis KillingRigidity RealSmoothSobolev PhysicalPhaseSpace
open AdjointScalar DistributionAffine DistributionAffine2D PhysicalMean Periodization
open GlobalVectorCalculus PhysicalStress

set_option maxHeartbeats 650000

local notation "XY" => (ℝ × ℝ)

private def flipIndex : Lattice ≃ Lattice :=
  (Equiv.refl ℤ).prodCongr (Equiv.neg ℤ)

private theorem flip_shift (n : Lattice) :
    flipY (shift 1 n) = shift 1 (flipIndex n) := by
  change flipY (shift 1 n) = shift 1 (n.1,-n.2)
  simp [shift]

/-- Lattice summation preserves the reflection type. -/
theorem periodize_flipY (f : XY → ℝ) (ε : ℝ)
    (hf : ∀ p, f (flipY p) = ε * f p) (p : XY) :
    periodize 1 f (flipY p) = ε * periodize 1 f p := by
  calc
    _ = ∑ᶠ n : Lattice, f (flipY p + shift 1 (flipIndex n)) :=
      (finsum_comp_equiv flipIndex (f := fun n => f (flipY p + shift 1 n))).symm
    _ = periodize 1 (fun x => ε • f x) p := by
      unfold periodize
      congr 1
      funext n
      rw [← flip_shift,← map_add,hf]
      rfl
    _ = _ := congrFun (periodize_smul_const 1 f ε) p

private theorem flip_cell (U : SmoothField) :
    (∫ p in cell 1, (U : XY → XY) (flipY p)) = physicalMean U := by
  let T := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.subLeft (1:ℝ))
  have h : MeasurePreserving T volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume 1)
  have ht : T ⁻¹' (cell 1) = cell 1 := by
    ext p
    change ((0 ≤ p.1 ∧ 0 ≤ 1-p.2) ∧ p.1 ≤ 1 ∧ 1-p.2 ≤ 1) ↔
      ((0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1)
    constructor
    · rintro ⟨⟨hx,hy⟩,hx',hy'⟩
      exact ⟨⟨hx,by linarith⟩,hx',by linarith⟩
    · rintro ⟨⟨hx,hy⟩,hx',hy'⟩
      exact ⟨⟨hx,by linarith⟩,hx',by linarith⟩
  have h' := h.restrict_preimage (show MeasurableSet (cell 1) from measurableSet_Icc)
  rw [ht] at h'
  refine Eq.trans ?_ (h'.integral_comp' (U : XY → XY))
  apply integral_congr_ae
  filter_upwards with p
  have he : T p = flipY p + shift 1 (0,1) := by
    change (p.1,1-p.2) = _
    ext <;> simp [shift]
    ring
  rw [he,periodic]

/-- The transformed field S ∘ U ∘ S. -/
def reflected (U : SmoothField) : SmoothField :=
  ⟨fun p => flipY ((U : XY → XY) (flipY p)),
    flipY.contDiff.comp ((smooth U).comp flipY.contDiff), by
      intro p n
      dsimp only
      rw [map_add,flip_shift,periodic]⟩

theorem reflected_mean (U : SmoothField) :
    physicalMean (reflected U) = flipY (physicalMean U) := by
  have hu := continuous_integrable _ ((smooth U).continuous.comp flipY.continuous)
  exact (flipY.integral_comp_comm hu).trans (congrArg flipY (flip_cell U))

private theorem reflect_deriv (f : XY → ℝ) (hf : Differentiable ℝ f) (p v : XY) :
    fderiv ℝ (fun t => f (flipY t)) p v = fderiv ℝ f (flipY p) (flipY v) := by
  change fderiv ℝ (f ∘ flipY) p v = _
  rw [fderiv_comp p (hf _) (flipY.differentiable _),flipY.fderiv]
  rfl

private theorem reflect_x (f : XY → ℝ) (hf : Differentiable ℝ f) (p : XY) :
    fderiv ℝ (fun t => f (flipY t)) p (1,0) = fderiv ℝ f (flipY p) (1,0) := by
  rw [reflect_deriv f hf,show flipY (1,0) = (1,0) by simp]

private theorem reflect_y (f : XY → ℝ) (hf : Differentiable ℝ f) (p : XY) :
    fderiv ℝ (fun t => f (flipY t)) p (0,1) = -fderiv ℝ f (flipY p) (0,1) := by
  rw [reflect_deriv f hf,show flipY (0,1) = -(0,1) by simp,map_neg]

theorem reflected_div (U : SmoothField) (hU : U ∈ solenoidalFields) :
    reflected U ∈ solenoidalFields := by
  let f := fun p => ((U : XY → XY) p).1
  let g := fun p => ((U : XY → XY) p).2
  intro p
  change fderiv ℝ (fun x => f (flipY x)) p (1,0) +
    fderiv ℝ (fun x => -g (flipY x)) p (0,1) = 0
  rw [reflect_x f ((smooth U).fst.differentiable (by simp)),
    fderiv_fun_neg,neg_apply,
    reflect_y g ((smooth U).snd.differentiable (by simp)),neg_neg]
  exact hU (flipY p)

theorem reflected_curl (U : SmoothField) (p : XY) :
    planarCurl (reflected U) p = -planarCurl U (flipY p) := by
  let f := fun p => ((U : XY → XY) p).1
  let g := fun p => ((U : XY → XY) p).2
  change fderiv ℝ (fun x => -g (flipY x)) p (1,0) -
    fderiv ℝ (fun x => f (flipY x)) p (0,1) =
      -(fderiv ℝ g (flipY p) (1,0) - fderiv ℝ f (flipY p) (0,1))
  rw [fderiv_fun_neg,neg_apply,
    reflect_x g ((smooth U).snd.differentiable (by simp)),
    reflect_y f ((smooth U).fst.differentiable (by simp))]
  ring

variable {D : Set (ℝ × ℝ)}

/-- The reflection of the reconstructed velocity follows from its divergence,
curl and spatial mean. -/
theorem reflected_velocity (q : localTests D) (hq : mean (per D q) = 0) (ε : ℝ)
    (hs : ∀ p : XY, (q : SchwartzMap XY ℝ) (p.1,-p.2) = ε * (q : SchwartzMap XY ℝ) p) :
    reflected (velocity (per D q)) = (-ε) • velocity (per D q) := by
  rw [← map_smul]
  apply velocity_unique _ _ (reflected_div _ (velocity_div _))
  · rw [reflected_mean,velocity_mean,map_zero]
  · intro p
    rw [reflected_curl,← curl_apply,curl_velocity,hq,sub_zero]
    have he : (per D q : XY → ℝ) (flipY p) = ε * (per D q : XY → ℝ) p :=
      periodize_flipY (q : SchwartzMap XY ℝ) ε hs p
    have hm : mean ((-ε) • per D q) = -ε * mean (per D q) :=
      integral_const_mul _ _
    rw [he,hm,hq,mul_zero,sub_zero]
    change _ = -ε * (per D q : XY → ℝ) p
    rw [neg_mul]

/-- Both even and odd vorticities give zero diagonal torque. -/
theorem torque_parity (q : localTests D) (hq : mean (per D q) = 0)
    (ε : ℝ) (hε : ε^2 = 1)
    (hs : ∀ p : XY, (q : SchwartzMap XY ℝ) (p.1,-p.2) = ε * (q : SchwartzMap XY ℝ) p) :
    torque q q = 0 := by
  let U := velocity (per D q)
  let f := fun p => (q : SchwartzMap XY ℝ) p * GreenLogarithm.dot p ((U : XY → XY) p)
  have he (p : XY) : flipY ((U : XY → XY) (flipY p)) = -ε • (U : XY → XY) p :=
    congrArg (fun z : SmoothField => (z : XY → XY) p) (reflected_velocity q hq ε hs)
  have hd (p v : XY) : GreenLogarithm.dot (flipY p) v = GreenLogarithm.dot p (flipY v) := by
    simp [GreenLogarithm.dot]
  have ho (p : XY) : f (flipY p) = -f p := by
    have hp : (q : SchwartzMap XY ℝ) (flipY p) = ε * (q : SchwartzMap XY ℝ) p := hs p
    dsimp only [f]
    rw [hp,hd,he]
    simp only [GreenLogarithm.dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination
      -(q : SchwartzMap XY ℝ) p *
        (p.1 * ((U : XY → XY) p).1 + p.2 * ((U : XY → XY) p).2) * hε
  have h := integral_flipY f
  simp_rw [ho] at h
  rw [integral_neg] at h
  change (∫ p, f p) = 0
  linarith

/-- A mixed derivative reverses reflection parity. -/
theorem mixed_odd (φ : localTests D)
    (hs : ∀ p : XY, (φ : SchwartzMap XY ℝ) (p.1,-p.2) = (φ : SchwartzMap XY ℝ) p)
    (p : XY) :
    (LocalMoments.mixed φ : SchwartzMap XY ℝ) (p.1,-p.2) =
      -(LocalMoments.mixed φ : SchwartzMap XY ℝ) p := by
  let ψ := testDerivative D (1,0) φ
  have hx : (fun x => (φ : SchwartzMap XY ℝ) (flipY x)) = (φ : SchwartzMap XY ℝ) :=
    funext hs
  have hy : (fun x => (ψ : SchwartzMap XY ℝ) (flipY x)) = (ψ : SchwartzMap XY ℝ) := by
    funext x
    have hd := reflect_x _ (φ : SchwartzMap XY ℝ).differentiable x
    rw [hx] at hd
    exact hd.symm
  have hd := reflect_y _ (ψ : SchwartzMap XY ℝ).differentiable p
  rw [hy] at hd
  have he := (congrArg Neg.neg hd).symm
  rw [neg_neg] at he
  exact he

theorem torque_mixed_zero (φ : localTests D)
    (hs : ∀ p : XY, (φ : SchwartzMap XY ℝ) (p.1,-p.2) = (φ : SchwartzMap XY ℝ) p) :
    torque (LocalMoments.mixed φ) (LocalMoments.mixed φ) = 0 := by
  apply torque_parity _ _ (-1) (by norm_num)
  · intro p
    rw [neg_one_mul]
    exact mixed_odd φ hs p
  · rw [per_mean]
    exact integral_testDerivative_eq_zero _ _

end ControlFoundations.ScalarForcing
