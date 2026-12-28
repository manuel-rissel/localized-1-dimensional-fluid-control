module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.AdjointPushLie
public import FlowAnalysis.PeriodicFlowJoint
public import FlowAnalysis.PeriodicFlowJacobian
public import FlowAnalysis.PeriodicFlowTorus
public import FlowAnalysis.SmoothSobolevFamily
public import FlowAnalysis.PhysicalMean

/-!
# One-form transport under a complete periodic flow

Pulling a one-form back by the inverse flow transports its support by the
forward flow. Differentiating the group identity at zero gives its evolution
at arbitrary times in each Sobolev norm.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.AdjointPush

open Set FlowAnalysis RealSmoothSobolev Periodization LocalTorusForcing TorusFourier
open PeriodicForwardFlow PeriodicFlowVariational PeriodicFlowDerivative PeriodicFlowTorus
open PeriodicFlowJacobian

def field (Y : SmoothField) : PeriodicForwardFlow.Field := ⟨Y,smooth Y,periodic Y⟩

def raw (Y F : SmoothField) (t : ℝ) (x : Plane) : Plane :=
  transpose (variational (field Y) (-t) x : Plane →L[ℝ] Plane)
    ((F : Plane → Plane) (flow (field Y) (-t) x))

theorem raw_contDiff (Y F : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (raw Y F)) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Plane => (-z.1,z.2)) :=
    contDiff_fst.neg.prodMk contDiff_snd
  exact contDiff_transpose ((PeriodicFlowJoint.variational_joint_contDiff (field Y)).comp h)
    ((smooth F).comp ((PeriodicFlowJoint.flow_contDiff (field Y)).comp h))

theorem variational_shift (Z : PeriodicForwardFlow.Field) (t : ℝ) (x : Plane) (n : Lattice) :
    (variational Z t (x + shift 1 n) : Plane →L[ℝ] Plane) =
      (variational Z t x : Plane →L[ℝ] Plane) := by
  rw [←(flow_hasFDerivAt_space Z t (x+shift 1 n)).fderiv,
    ←(flow_hasFDerivAt_space Z t x).fderiv,← fderiv_comp_add_right]
  simp only [flow_shift,fderiv_add_const]

theorem raw_periodic (Y F : SmoothField) (t : ℝ) (x : Plane) (n : Lattice) :
    raw Y F t (x + shift 1 n) = raw Y F t x := by
  rw [raw,raw,variational_shift,flow_shift,periodic F]

def push (Y : SmoothField) (t : ℝ) (F : SmoothField) : SmoothField :=
  ⟨raw Y F t, GlobalBackgroundEvolution.slice_contDiff (raw Y F) (raw_contDiff Y F) t,
   raw_periodic Y F t⟩

theorem push_contDiff (Y F : SmoothField) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Plane => (push Y q.1 F : Plane → Plane) q.2) :=
  raw_contDiff Y F

theorem push_apply (Y : SmoothField) (t : ℝ) (F : SmoothField) (x : Plane) :
    (push Y t F : Plane → Plane) x =
      transpose (fderiv ℝ (flow (field Y) (-t)) x)
        ((F : Plane → Plane) (flow (field Y) (-t) x)) := by
  rw [(flow_hasFDerivAt_space _ _ _).fderiv]
  rfl

@[simp] theorem push_zero (Y F : SmoothField) : push Y 0 F = F := by
  apply Subtype.ext
  funext x
  change raw Y F 0 x = _
  simp [raw,flow_zero,variational_zero,transpose]

theorem transpose_comp (A B : Plane →L[ℝ] Plane) (v : Plane) :
    transpose (A.comp B) v = transpose B (transpose A v) := by
  ext <;> simp only [transpose, ContinuousLinearMap.comp_apply,
    linearMap_apply_coordinates A (B (1,0)), linearMap_apply_coordinates A (B (0,1)),
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem variational_add (Z : PeriodicForwardFlow.Field) (s t : ℝ) (x : Plane) :
    (variational Z (s+t) x : Plane →L[ℝ] Plane) =
      (variational Z s (flow Z t x) : Plane →L[ℝ] Plane).comp
        (variational Z t x : Plane →L[ℝ] Plane) := by
  apply (flow_hasFDerivAt_space Z (s+t) x).unique
  rw [show flow Z (s+t) = flow Z s ∘ flow Z t from funext (flow_add Z s t)]
  exact (flow_hasFDerivAt_space Z s (flow Z t x)).comp x (flow_hasFDerivAt_space Z t x)

theorem push_add (Y : SmoothField) (s t : ℝ) (F : SmoothField) :
    push Y (s+t) F = push Y s (push Y t F) := by
  apply Subtype.ext
  funext x
  change raw Y F (s+t) x = raw Y (push Y t F) s x
  rw [raw, raw, show -(s+t) = -t + -s by ring, variational_add, flow_add, transpose_comp]
  rfl

@[simp] theorem push_neg_left (Y : SmoothField) (t : ℝ) (F : SmoothField) :
    push Y (-t) (push Y t F) = F := by
  rw [← push_add, neg_add_cancel, push_zero]

@[simp] theorem push_neg_right (Y : SmoothField) (t : ℝ) (F : SmoothField) :
    push Y t (push Y (-t) F) = F := by
  rw [← push_add, add_neg_cancel, push_zero]

theorem push_eq_zero (Y : SmoothField) (t : ℝ) (F : SmoothField) (x : Plane)
    (hx : (F : Plane → Plane) x = 0) :
    (push Y t F : Plane → Plane) (flow (field Y) t x) = 0 := by
  rw [push_apply,flow_neg_left,hx]
  simp [transpose]

theorem push_eq_zero_iff (Y : SmoothField) (t : ℝ) (F : SmoothField) (x : Plane) :
    (push Y t F : Plane → Plane) (flow (field Y) t x) = 0 ↔ (F : Plane → Plane) x = 0 := by
  refine ⟨fun h => ?_,push_eq_zero Y t F x⟩
  simpa only [push_neg_left, flow_neg_left] using
    push_eq_zero Y (-t) (push Y t F) (flow (field Y) t x) h

theorem push_support (Y : SmoothField) (t : ℝ) (F : SmoothField) :
    Function.support (PhysicalMean.quotient (push Y t F) (smooth _) (periodic _)) =
      torusFlowHomeomorph (field Y) t '' Function.support
        (PhysicalMean.quotient F (smooth _) (periodic _)) := by
  ext q
  obtain ⟨q,rfl⟩ := (torusFlowHomeomorph (field Y) t).surjective q
  simp only [Set.mem_image, (torusFlowHomeomorph (field Y) t).injective.eq_iff, exists_eq_right]
  obtain ⟨x,rfl⟩ := toTorus_surjective q
  change PhysicalMean.quotient _ _ _ (torusFlow (field Y) t (toTorus x)) ≠ 0 ↔ _
  rw [torusFlow_toTorus,PhysicalMean.quotient_toTorus]
  exact not_congr (push_eq_zero_iff Y t F x)

theorem push_tsupport (Y : SmoothField) (t : ℝ) (F : SmoothField) :
    tsupport (PhysicalMean.quotient (push Y t F) (smooth _) (periodic _)) =
      torusFlowHomeomorph (field Y) t '' tsupport
        (PhysicalMean.quotient F (smooth _) (periodic _)) := by
  unfold tsupport
  rw [Homeomorph.image_closure, push_support]

private theorem dot_deriv {u v : ℝ → Plane} {u' v' : Plane} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (u s).1 * (v s).1 + (u s).2 * (v s).2)
      (u'.1 * (v t).1 + u'.2 * (v t).2 + ((u t).1 * v'.1 + (u t).2 * v'.2)) t := by
  have hu1 : HasDerivAt (fun s => (u s).1) u'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hu2 : HasDerivAt (fun s => (u s).2) u'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu
  have hv1 : HasDerivAt (fun s => (v s).1) v'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  have hv2 : HasDerivAt (fun s => (v s).2) v'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  convert (hu1.fun_mul hv1).fun_add (hu2.fun_mul hv2) using 1
  ring

theorem pull_zero (Y F : SmoothField) (x : Plane) :
    HasDerivAt (fun s : ℝ => (push Y (-s) F : Plane → Plane) x)
      ((lie Y F : Plane → Plane) x) 0 := by
  let Z := field Y
  have hv : HasDerivAt (fun s : ℝ => (F : Plane → Plane) (flow Z s x))
      (fderiv ℝ (F : Plane → Plane) x (Z.value x)) 0 := by
    simpa only [flow_zero,Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => flow Z r x) 0
        ((smooth F).differentiable (by simp) (flow Z 0 x)).hasFDerivAt
        (flow_hasDerivAt Z 0 x)
  have hd := (dot_deriv (variational_apply_hasDerivAt Z 0 x (1,0)) hv).prodMk
    (dot_deriv (variational_apply_hasDerivAt Z 0 x (0,1)) hv)
  change HasDerivAt (fun s => raw Y F (-s) x) _ _
  simp only [raw,neg_neg]
  simp only [flow_zero,variational_zero,ContinuousLinearEquiv.refl_apply] at hd
  convert hd using 1
  · rfl
  · ext <;> simp [transpose,Z,field,add_comm]

theorem push_deriv (Y F : SmoothField) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => (push Y s F : Plane → Plane) x)
      (-((lie Y (push Y t F) : Plane → Plane) x)) t := by
  have h : HasDerivAt (fun s : ℝ => (push Y (-s) (push Y t F) : Plane → Plane) x)
      ((lie Y (push Y t F) : Plane → Plane) x) (t-t) := by
    rw [sub_self]
    exact pull_zero Y (push Y t F) x
  have hd := h.scomp t ((hasDerivAt_id t).const_sub t)
  simpa only [Function.comp_def,id_eq,← push_add,neg_sub,sub_add_cancel,neg_smul,one_smul] using hd

theorem push_hasDerivAt (m : ℕ) (Y F : SmoothField) (t : ℝ) :
    HasDerivAt (fun s => realize m (push Y s F)) (-realize m (lie Y (push Y t F))) t := by
  have he : GlobalBackgroundEvolution.timeDerivative (raw Y F) t =
      ((-lie Y (push Y t F) : SmoothField) : Plane → Plane) := by
    funext x
    exact (GlobalBackgroundEvolution.hasDerivAt_timeDerivative (raw Y F) (raw_contDiff Y F)
      t x).unique (push_deriv Y F t x)
  rw [← map_neg]
  convert SmoothSobolevFamily.hasDerivAt_planarSobolev m (raw Y F) (raw_contDiff Y F)
    (raw_periodic Y F) t using 1
  · rfl
  rw [realize_apply]
  exact CoreTransportSobolev.planarSobolev_congr m _ _ _ _ _ _ he.symm

end ControlFoundations.AdjointPush
