module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.ForcedMean
public import ControlFoundations.SmoothTargetReduction
public import ControlFoundations.SobolevDissipation

/-!
# Mean obstruction for a single spatial profile

The two constant test velocities detect an invariant line for the change
in the spatial average. No divergence or support condition on the actuator
is required. The obstructed target is a smooth real solenoidal constant
velocity. It is at positive distance even from the closure of all states
reachable from rest by a scalar forcing along the given profile.
-/

@[expose] public section
noncomputable section

namespace ControlFoundations.ScalarForcing

open Set MeasureTheory Registry Momentum

variable {ν T t : ℝ} {u₀ : L2} {u : ℝ → L2} {α : ℝ → ℝ} {W : C(Torus,Plane)}

/-- The change in the actual vector mean is determined by a single number,
the time integral of the control. Only the weak equation is used. -/
theorem mean_of_single_force
    (hu : Solution ν T u₀ (fun s => α s • toL2 W) u) (ht : t ∈ Icc 0 T) :
    mean (u t) = mean u₀ + (∫ s in (0:ℝ)..t, α s) • mean (toL2 W) := by
  have h₀ : IsReal u₀ := hu.initial ▸ (hu.solenoidal 0 ⟨le_rfl,ht.1.trans ht.2⟩).1
  funext i
  have h := solution_constant_test_balance hu (direction i) t ht
  simp only [pairing_smul_left,intervalIntegral.integral_mul_const] at h
  simp only [pairing_coordinate] at h
  rw [Pi.add_apply,Pi.smul_apply,← ForcedMean.real_mean (hu.solenoidal t ht).1 i,
    h,Complex.ofReal_add,ForcedMean.real_mean h₀ i,Complex.ofReal_mul,mean_toL2,
    Complex.ofReal_re,Complex.real_smul]

/-- In particular all means reachable from rest belong to the same real
line (possibly the zero subspace), independently of viscosity and time. -/
theorem mean_from_rest
    (hu : Solution ν T 0 (fun s => α s • toL2 W) u) (ht : t ∈ Icc 0 T) :
    mean (u t) ∈ Submodule.span ℝ {mean (toL2 W)} := by
  rw [mean_of_single_force hu ht,← ForcedMean.meanCLM_apply (0 : L2),map_zero,zero_add]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))

private theorem misses_coordinate (w : Fin 2 → ℂ) :
    ∃ i, mean (toL2 (constantField (direction i))) ∉ Submodule.span ℝ {w} := by
  have coords (i j : Fin 2) :
      mean (toL2 (constantField (direction i))) j = if i = j then 1 else 0 := by
    rw [mean_toL2]
    fin_cases i <;> fin_cases j <;> simp [component,direction]
  by_cases hw : w 0 = 0
  · refine ⟨0,?_⟩
    intro h
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h
    have h₀ := congrFun hb 0
    simp [Pi.smul_apply,hw,coords] at h₀
  · refine ⟨1,?_⟩
    intro h
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h
    have h₀ := congrFun hb 0
    have h₁ := congrFun hb 1
    have hzero : b = 0 := by simpa [Pi.smul_apply,hw,coords] using h₀
    simp [hzero,coords] at h₁

/-- Even a nonsolenoidal profile fails for unrestricted means. A constant
target in every Sobolev space cannot be approximated in physical L², and
its constant-mode projection cannot be attained. The same target and
positive lower bound work for every time, viscosity and scalar input. -/
theorem single_profile_mean_obstruction (W : C(Torus,Plane)) :
    ∃ i : Fin 2, ∃ ε : ℝ, 0 < ε ∧
      let y := toL2 (constantField (direction i))
      Velocity y ∧ (∀ r : ℕ, MemHs r y) ∧
      ∀ ν T : ℝ, 0 ≤ T → ∀ (α : ℝ → ℝ) (u : ℝ → L2),
        Solution ν T 0 (fun t => α t • toL2 W) u →
        ε ≤ ordinaryL2Norm (u T - y) ∧ ¬ SameProjection WeakControl.constants (u T) y := by
  let M := Submodule.span ℝ {mean (toL2 W)}
  obtain ⟨i,hi⟩ := misses_coordinate (mean (toL2 W))
  let y := toL2 (constantField (direction i))
  have hy : Velocity y := SmoothTargetReduction.smooth_velocity
    (constantField_smooth _) (constantField_divergence _)
  have hmiss : y ∉ ForcedMean.meanCLM ⁻¹' (M : Set (Fin 2 → ℂ)) := by
    rw [mem_preimage,ForcedMean.meanCLM_apply]
    exact hi
  have hclosed := M.closed_of_finiteDimensional.preimage ForcedMean.meanCLM.continuous
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl y hmiss
  refine ⟨i,period*r,mul_pos period_pos hr,hy,
    fun j => SmoothTargetReduction.smooth_memHs j (constantField_smooth _),?_⟩
  intro ν T hT α u hu
  have ht : T ∈ Icc (0:ℝ) T := ⟨hT,le_rfl⟩
  have hmean := mean_from_rest hu ht
  constructor
  · apply mul_le_mul_of_nonneg_left _ period_pos.le
    rw [← dist_eq_norm]
    apply le_of_not_gt
    intro h
    apply hball h
    rw [mem_preimage,ForcedMean.meanCLM_apply]
    exact hmean
  · intro h
    have he := (ForcedMean.sameProjection_iff (hu.solenoidal T ht).1 hy.1).mp h
    exact hi (he ▸ hmean)

end ControlFoundations.ScalarForcing
