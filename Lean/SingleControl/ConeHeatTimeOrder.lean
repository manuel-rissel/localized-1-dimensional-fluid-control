module
public import SingleControl.ConeHeatMultiplier

/-! # Sobolev order of every time derivative -/

@[expose] public noncomputable section
namespace SingleControl.Cone.Passive
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter Topology
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 600000

variable {Ω Γ : Set Plane} {T t : ℝ} {J : ℝ → H Ω}

variable {k : ℕ} {u v : ℝ → Scalar Ω} {α : ℝ → ℝ}

section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → E}

theorem time_diff (hf : ContDiffOn ℝ ∞ f (Ioo 0 T)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioo 0 T) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioo (by simp)

theorem linear_time (A : E →L[ℝ] X) (hf : ContDiffOn ℝ ∞ f (Ioo 0 T)) (n : ℕ)
    (ht : t ∈ Ioo 0 T) :
    iteratedDeriv n (A ∘ f) t = A (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he : EqOn (iteratedDeriv n (A ∘ f)) (A ∘ iteratedDeriv n f) (Ioo 0 T) := fun _ h => ih h
    have hd := ((time_diff hf n).contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    rw [iteratedDeriv_succ,iteratedDeriv_succ,he.deriv isOpen_Ioo ht]
    exact (A.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

end

structure TimeOrder (Ω : Set Plane) (T : ℝ) (k : ℕ) (u : ℝ → Scalar Ω) : Prop where
  smooth : ContDiffOn ℝ ∞ u (Ioo 0 T)
  order : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo 0 T → Order Ω k (iteratedDeriv n u t : Scalar Ω)

theorem order_sum (h : Domain Ω Γ) {x y : Scalar Ω} (hx : Order Ω k x) (hy : Order Ω k y) :
    Order Ω k (x+y : Scalar Ω) := (hx.add hy).congr h (Lp.coeFn_add _ _).symm

theorem order_scale (h : Domain Ω Γ) {x : Scalar Ω} (hx : Order Ω k x) (a : ℝ) :
    Order Ω k (a • x : Scalar Ω) := (hx.smul a).congr h (Lp.coeFn_smul _ _).symm

theorem TimeOrder.add (a : TimeOrder Ω T k u) (b : TimeOrder Ω T k v) (h : Domain Ω Γ) :
    TimeOrder Ω T k (u+v) := by
  refine ⟨a.smooth.add b.smooth,?_⟩
  intro n t ht
  have ha : ContDiffAt ℝ n u t :=
    (a.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp)
  have hb : ContDiffAt ℝ n v t :=
    (b.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by simp)
  rw [iteratedDeriv_add ha hb]
  exact order_sum h (a.order n t ht) (b.order n t ht)

theorem TimeOrder.derivative (a : TimeOrder Ω T k u) : TimeOrder Ω T k (deriv u) := by
  refine ⟨a.smooth.deriv_of_isOpen isOpen_Ioo (by simp),?_⟩
  intro n t ht
  rw [← iteratedDeriv_succ']
  exact a.order _ _ ht

theorem TimeOrder.scale (a : TimeOrder Ω T k u) (h : Domain Ω Γ) (ha : ContDiff ℝ ∞ α) :
    TimeOrder Ω T k (α • u) := by
  refine ⟨ha.contDiffOn.smul a.smooth,?_⟩
  intro n t ht
  induction n generalizing α u with
  | zero =>
    rw [iteratedDeriv_zero]
    exact order_scale h (x := u t) (by simpa only [iteratedDeriv_zero] using a.order 0 t ht) (α t)
  | succ n ih =>
    obtain ⟨ha₀,ha'⟩ := contDiff_infty_iff_deriv.mp ha
    have he : EqOn (deriv (α • u)) (deriv α • u + α • deriv u) (Ioo 0 T) := by
      intro r hr
      have hu := (a.smooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
      exact ((ha₀ r).hasDerivAt.smul hu.hasDerivAt).deriv.trans (add_comm _ _)
    have h₁ : ContDiffAt ℝ n (deriv α • u) t :=
      (ha'.contDiffAt.smul (a.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht))).of_le (by simp)
    have h₂ : ContDiffAt ℝ n (α • deriv u) t :=
      (ha.contDiffAt.smul (a.derivative.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht))).of_le (by simp)
    rw [iteratedDeriv_succ',(he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).iteratedDeriv_eq n,
      iteratedDeriv_add h₁ h₂]
    exact order_sum h (ih a ha') (ih a.derivative ha)

theorem time_scale_const (h : Domain Ω Γ) (T : ℝ) (ha : ContDiff ℝ ∞ α)
    {x : Scalar Ω} (hx : Order Ω k x) : TimeOrder Ω T k (fun t => α t • x) := by
  refine ⟨(ha.smul contDiff_const).contDiffOn,?_⟩
  intro n t ht
  rw [iteratedDeriv_smul_const (ha.contDiffAt.of_le (m := n) (by simp))]
  exact order_scale h hx _

end SingleControl.Cone.Passive
