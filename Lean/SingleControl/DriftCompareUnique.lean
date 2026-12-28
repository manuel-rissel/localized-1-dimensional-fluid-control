module
public import SingleControl.DriftCompareSolution

/-! # Uniqueness for prescribed drift and intrinsic trace -/

@[expose] public noncomputable section
namespace SingleControl.DriftCompare
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {ν T : ℝ}
  {D : ℝ → H Ω} {z : Scalar Ω} {G : H Ω}
local notation "τ" => volume.restrict (Icc (0:ℝ) T)

open Wall.Kinetic Planar.WallData
variable {c : Planar.WallData.Wall dom} {φ : ℝ → Plane → ℝ} {x : Scalar Ω}
  {w y : ℝ → Scalar Ω} {W V F A B : ℝ → H Ω}

private theorem trace_sub {v : Scalar Ω} {P : H Ω} {f : Plane → ℝ}
    (hz : HasTrace dom f z G) (hv : HasTrace dom f v P) :
    DirichletGraph (z-v) (G-P) := by
  obtain ⟨g,hg,he,hz'⟩ := hz
  have hp := hz'.sub ((trace_iff dom hg he _ _).mp hv)
  simpa only [sub_sub_sub_cancel_right] using hp

private theorem zero (dom : Domain Ω Γ) (hd : Admissible T D) (hν : 0 < ν)
    (hw : ContinuousOn w (Icc 0 T)) (hW : MemLp W 2 τ) (hA : MemLp A 2 τ)
    (he : WeakFlux T w A) (h₀ : w 0 = 0)
    (hg : ∀ᵐ t ∂τ, DirichletGraph (w t) (W t))
    (hp : ∀ᵐ t ∂τ, Product (w t) (D t) (A t + ν • W t)) :
    EqOn w 0 (Icc 0 T) := by
  intro s hs
  have h := he.chain hw hA hW hg hs
  rw [h₀,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
    intervalIntegral.integral_of_le hs.1] at h
  have hi : (∫ t in Ioc (0:ℝ) s, ⟪W t,A t⟫_ℝ) ≤ 0 := by
    apply integral_nonpos_of_ae
    have hsub : Ioc (0:ℝ) s ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [hd.cancellation dom,hp,hg] with t ht he' hg'
    have ha := ht _ _ _ hg' he'
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at ha
    exact (le_add_of_nonneg_right (mul_nonneg hν.le (sq_nonneg _))).trans_eq ha
  change w s = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w s)])

theorem Solution.unique (r : Solution dom ν T D F φ x w W)
    (s : Solution dom ν T D F φ x y V) (hd : Admissible T D) (hν : 0 < ν)
    (hf : MemLp F 2 τ) : EqOn w y (Icc 0 T) ∧ W =ᵐ[τ] V := by
  obtain ⟨A,hA,ha,he⟩ := r.equation
  obtain ⟨B,hB,hb,hs⟩ := s.equation
  have hf' := (turnField Ω).comp_memLp' hf
  have he' := he.sub hs ((hA.sub (r.dissipation.const_smul ν)).add hf')
    ((hB.sub (s.dissipation.const_smul ν)).add hf')
  have hg : ∀ᵐ t ∂τ, DirichletGraph ((w-y) t) ((W-V) t) := by
    filter_upwards [r.trace,s.trace] with t ht ht' using trace_sub ht ht'
  have hz : EqOn (w-y) 0 (Icc 0 T) := by
    refine zero dom hd hν (r.continuous.sub s.continuous) (r.dissipation.sub s.dissipation)
      (((hA.sub (r.dissipation.const_smul ν)).add hf').sub
        ((hB.sub (s.dissipation.const_smul ν)).add hf')) he' ?_ hg ?_
    · rw [Pi.sub_apply,r.initial,s.initial,sub_self]
    filter_upwards [ha,hb] with t ht ht'
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,add_sub_add_right_eq_sub,smul_sub]
    rw [show A t - ν • W t - (B t - ν • V t) + (ν • W t - ν • V t) = A t - B t by abel]
    filter_upwards [ht,ht',Lp.coeFn_sub (A t) (B t),Lp.coeFn_sub (w t) (y t)]
      with p h₁ h₂ h₃ h₄
    rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,sub_smul]
  refine ⟨fun _ ht => sub_eq_zero.mp (hz ht),?_⟩
  filter_upwards [hg,ae_restrict_mem measurableSet_Icc] with t ht h
  rw [hz h,Pi.zero_apply] at ht
  exact sub_eq_zero.mp ht.zero_gradient

/-- Existence and uniqueness in the energy spaces. Equality of the
gradient is almost everywhere, while the scalar equality holds at all times. -/
theorem prescribed_drift (hν : 0 < ν) (hT : 0 < T) (hd : Admissible T D)
    (hφ : SmoothTrace c φ) (hf : MemLp F 2 τ) (x : Scalar Ω) :
    ∃ w W, Solution dom ν T D F φ x w W ∧ ∀ y V, Solution dom ν T D F φ x y V →
      EqOn w y (Icc 0 T) ∧ W =ᵐ[τ] V := by
  obtain ⟨w,W,h⟩ := exists_solution hν hT hd hφ hf x
  exact ⟨w,W,h,fun _ _ h' => h.unique h' hd hν hf⟩

end SingleControl.DriftCompare
