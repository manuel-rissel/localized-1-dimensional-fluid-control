module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ScalarForcing.Reduction
public import ControlFoundations.SmoothTargetReduction
public import ControlFoundations.SobolevDissipation

/-!
# Zero inputs fail even for approximate controllability from rest

The actual energy identity in the statement forces every solution
with zero data and zero force to vanish. A fixed nonzero target in
the same momentum class therefore has a strictly positive error for
all positive times and viscosities. The least-number assertion uses
a control family indexed by Fin n, so that n = 0 gives an empty sum.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.ScalarForcing

open Set MeasureTheory Registry

variable {ω : Set Torus} {ν T : ℝ}

/-- The same terminal property as for one input, with n fixed profiles
and n scalar controls supported in an arbitrary final interval. -/
def CanControlWith (ω : Set Torus) (n : ℕ) : Prop :=
  ∃ g : Fin n → C(Torus, Registry.Plane),
    (∀ i, IsSmooth (g i) ∧ tsupport (g i) ⊆ ω ∧ HasCompactSupport (g i) ∧
      (∀ x, divergence (lift (g i)) x = 0) ∧ (∫ q, g i q ∂haar) = 0) ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ r : ℕ,
    ∀ f : ℝ → L2, PrescribedForce r T f →
    ∀ x y : L2, Velocity x → Velocity y → MemHs r y →
    mean y = mean x + (∫ t in (0:ℝ)..T, mean (f t)) →
    ∀ ε : ℝ, 0 < ε → ∀ E : Submodule ℝ L2, FiniteDimensional ℝ E →
    ∀ δ : ℝ, 0 < δ → δ < T →
    ∃ c : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (c i) ∧ HasCompactSupport (c i) ∧
      tsupport (c i) ⊆ Ioo (T-δ) T) ∧
      ∃ u : ℝ → L2, Solution ν T x (fun t => f t + ∑ i, c i t • toL2 (g i)) u ∧
        Terminal r ε E (u T) y

theorem one_input (h : Statement ω) : CanControlWith ω 1 := by
  obtain ⟨W,hW,hctrl⟩ := h
  obtain ⟨hs,ht,hk,hd,hz,_⟩ := hW
  refine ⟨fun _ => W,fun _ => ⟨hs,ht,hk,hd,hz⟩,?_⟩
  intro ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hδ
  obtain ⟨α,hs',hk',ht',u,hu,hterm⟩ :=
    hctrl ν T hν hT r f hf x y hx hy hr hm ε hε E hE δ hd hδ
  exact ⟨fun _ => α,fun _ => ⟨hs',hk',ht'⟩,u,by simpa using hu,hterm⟩

/-- Energy balance excludes every nonzero trajectory from rest with
the zero force. -/
theorem rest_of_zero_input (hν : 0 ≤ ν) {u : ℝ → L2} (hu : Solution ν T 0 0 u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t = 0 := by
  have hd : 0 ≤ ∫ s in (0:ℝ)..t, dissipation (u s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_nonneg
    intro s
    apply tsum_nonneg
    intro k
    unfold waveSq
    positivity
  have he := hu.balance t ht
  simp only [Pi.zero_apply,pairing,inner_zero_left,Complex.zero_re,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,intervalIntegral.integral_zero,
    mul_zero,add_zero] at he
  have hz := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hν) hd
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖u t‖]

theorem fixed_target {W : C(Torus, Registry.Plane)} (hW : IsProfile ω W) :
    Velocity (toL2 W) ∧ (∀ r : ℕ, MemHs r (toL2 W)) ∧ mean (toL2 W) = 0 ∧
    0 < ordinaryL2Norm (toL2 W) ∧
    ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ u, Solution ν T 0 0 u →
      hsNorm 0 (u T - toL2 W) = ordinaryL2Norm (toL2 W) := by
  obtain ⟨hs,_,_,hd,hmm,hne,_⟩ := hW
  refine ⟨SmoothTargetReduction.smooth_velocity hs hd,
    fun r => SmoothTargetReduction.smooth_memHs r hs,?_,
    mul_pos period_pos (norm_pos_iff.mpr hne),?_⟩
  · funext i
    rw [Momentum.mean_toL2,hmm]
    fin_cases i <;> simp [component]
  · intro ν T hν hT u hu
    rw [rest_of_zero_input hν.le hu (right_mem_Icc.mpr hT.le),zero_sub,
      SobolevNorm.hsNorm_zero,ordinaryL2Norm,norm_neg]
    rfl

/-- A single localized target witnesses failure of approximation for
every positive viscosity and time, even before asking for projections. -/
theorem zero_input_obstruction (hω : IsOpen ω) (hne : ω.Nonempty) :
    ∃ W, IsProfile ω W ∧ Velocity (toL2 W) ∧ (∀ r : ℕ, MemHs r (toL2 W)) ∧
      mean (toL2 W) = 0 ∧ 0 < ordinaryL2Norm (toL2 W) ∧
      ∀ ν T : ℝ, 0 < ν → 0 < T → ∀ u, Solution ν T 0 0 u →
        hsNorm 0 (u T - toL2 W) = ordinaryL2Norm (toL2 W) := by
  obtain ⟨W,hW⟩ := exists_profile hω hne
  exact ⟨W,hW,fixed_target hW⟩

private theorem rest_admissible :
    Velocity 0 ∧ mean 0 = 0 ∧ PrescribedForce 0 1 0 := by
  have hz : toL2 0 = 0 := by
    simpa only [zero_smul] using SmoothObservables.toL2_smul 0 0
  have hs : IsSmooth (0 : C(Torus,Registry.Plane)) := contDiff_const
  have hd : ∀ p, divergence (lift (0 : C(Torus,Registry.Plane))) p = 0 := by
    intro p
    change fderiv ℝ (fun _ : Registry.Plane => (0:ℝ)) p (1,0) +
      fderiv ℝ (fun _ : Registry.Plane => (0:ℝ)) p (0,1) = 0
    simp
  have hv : Velocity 0 := hz ▸ SmoothTargetReduction.smooth_velocity hs hd
  have hh : MemHs (max 2 0 - 1) 0 := hz ▸ SmoothTargetReduction.smooth_memHs _ hs
  refine ⟨hv,?_,⟨aestronglyMeasurable_const,Filter.Eventually.of_forall (fun _ => hh),
    integrable_const (hsNorm (max 2 0 - 1) 0 ^ 2)⟩,Filter.Eventually.of_forall (fun _ => hv.1)⟩
  funext i
  rw [← hz,Momentum.mean_toL2]
  fin_cases i <;> simp [component]

theorem no_empty_family {W : C(Torus, Registry.Plane)} (hW : IsProfile ω W) :
    ¬ CanControlWith ω 0 := by
  rintro ⟨g,_,hc⟩
  obtain ⟨hy,hr,hmy,hε,hgap⟩ := fixed_target hW
  obtain ⟨hx,hmx,hf⟩ := rest_admissible
  obtain ⟨c,_,u,hu,hterm⟩ := hc 1 1 one_pos one_pos 0 0 hf 0 (toL2 W) hx hy (hr 0)
    (by simp only [Pi.zero_apply,hmx,hmy,intervalIntegral.integral_zero,add_zero])
    _ hε ⊥ (by infer_instance) (1/2) (by norm_num) (by norm_num)
  have hsol : Solution 1 1 0 (fun _ => 0) u := by simpa using hu
  exact (hgap 1 1 one_pos one_pos u hsol).not_lt hterm.2.2.1

/-- Minimality in the mean-compatible problem with simultaneous
Sobolev approximation and exact finite-dimensional projections. -/
theorem minimal (h : Statement ω) : IsLeast {n : ℕ | CanControlWith ω n} 1 := by
  refine ⟨one_input h,?_⟩
  obtain ⟨W,hW,_⟩ := h
  intro n hn
  exact Nat.one_le_iff_ne_zero.mpr fun hzero => no_empty_family hW (hzero ▸ hn)

end ControlFoundations.ScalarForcing
