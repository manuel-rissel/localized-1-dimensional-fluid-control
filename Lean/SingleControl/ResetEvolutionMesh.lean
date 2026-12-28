module
public import SingleControl.ResetEvolution
public import SingleControl.ResetMesh
public import Planar.InteriorProof.ShortSteps
public import Boundary.Gluing

/-! # The exact mesh of free intervals and spatial averages -/
@[expose] public noncomputable section
namespace SingleControl.Reset
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
variable {Ω Γ : Set Plane} {ν a b s t δ M : ℝ} {q e : Scalar Ω} {F : ℝ → H Ω}
  {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} {B : Scalar Ω →L[ℝ] H Ω}

/-- Orthogonal projection onto the constants when e is a nonzero constant. -/
def average (e q : Scalar Ω) := (⟪e,q⟫_ℝ / ‖e‖^2) • e

theorem average_le (e q : Scalar Ω) : ‖average e q‖ ≤ ‖q‖ := by
  by_cases h : e = 0
  · simp [average,h]
  have hp := norm_pos_iff.mpr h
  rw [average,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖e‖),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e q) hp.le).trans_eq (by ring)

def cost (F : ℝ → H Ω) (a b : ℝ) := ∫ r in Ioo a b, ‖F r‖^2

theorem cost_nonneg (F : ℝ → H Ω) (a b : ℝ) : 0 ≤ cost F a b :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem cost_eq (hab : a ≤ b) (F : ℝ → H Ω) :
    cost F a b = ∫ r in a..b, ‖F r‖^2 := by
  rw [cost,intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]

theorem cost_add (ha : 0 ≤ a) (hab : a ≤ b) (hf : MemLp F 2 (volume.restrict (Icc 0 b))) :
    cost F 0 b = cost F 0 a + cost F a b := by
  have hi : IntegrableOn (fun r => ‖F r‖^2) (Icc 0 b) := hf.integrable_norm_pow (by norm_num)
  rw [cost_eq (ha.trans hab),cost_eq ha,cost_eq hab]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (hi.mono_set (Icc_subset_Icc_right hab)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hi.mono_set (Icc_subset_Icc_left ha)))).symm

theorem cost_shift (F : ℝ → H Ω) (a : ℝ) (hst : s ≤ t) :
    cost (fun u => F (a+u)) s t = cost F (a+s) (a+t) := by
  rw [cost_eq hst,cost_eq (by linarith : a+s ≤ a+t)]
  exact intervalIntegral.integral_comp_add_left (fun r => ‖F r‖^2) a

theorem cost_mono {c d : ℝ} (h : Ioo a b ⊆ Ioo c d)
    (hf : MemLp F 2 (volume.restrict (Icc c d))) : cost F a b ≤ cost F c d := by
  have hi : IntegrableOn (fun r => ‖F r‖^2) (Icc c d) := hf.integrable_norm_pow (by norm_num)
  exact integral_mono_measure (Measure.restrict_mono_set _ h)
    (Eventually.of_forall fun _ => sq_nonneg _) (hi.mono_set Ioo_subset_Icc_self)

/-- One actual unactuated flow, in its own elapsed time. -/
structure Step (ν δ : ℝ) (F : ℝ → H Ω) (q : Scalar Ω) where
  x : X Ω
  input : curl Ω x = q
  velocity : EnergyVelocity Ω ν δ (val Ω x) F
  path : CurlPath velocity

theorem step_exists (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ)
    (hf : MemLp F 2 (volume.restrict (Icc 0 δ))) (q : Scalar Ω) :
    Nonempty (Step ν δ F q) := by
  let x := reconstruction dom.curl_bijective q
  obtain ⟨v⟩ := dom.exists_energy_velocity hd hν (val Ω x) (val_mem Ω x) F hf
  obtain ⟨p⟩ := dom.strong_evolution hν δ hd x F hf v
  exact ⟨⟨x,curl_reconstruction _ _,v,p⟩⟩

theorem Step.initial (p : Step ν δ F q) (hd : 0 < δ) : p.path.z 0 = q :=
  (p.path.value 0 (left_mem_Icc.mpr hd.le) p.x p.velocity.initial.symm).symm.trans p.input

def stitch {X : Type} (a : ℝ) (u v : ℝ → X) (t : ℝ) := if t ≤ a then u t else v (t-a)

theorem stitch_left {X : Type} (u v : ℝ → X) (ht : t ≤ a) : stitch a u v t = u t :=
  ite_eq_left ht

theorem stitch_right {X : Type} (u v : ℝ → X) (ht : a < t) : stitch a u v t = v (t-a) :=
  ite_eq_right ht.not_ge

/-- The value at a division point is its incoming, pre-average trace.
Every later interval begins at the orthogonal projection of that trace.
The first interval has no initial averaging operation. -/
inductive Mesh (ν δ : ℝ) (F : ℝ → H Ω) (q e : Scalar Ω) (B : Scalar Ω →L[ℝ] H Ω) :
    ℝ → (ℝ → Scalar Ω) → (ℝ → H Ω) → (ℝ → H Ω) → Prop
  | first (p : Step ν δ F q) : Mesh ν δ F q e B δ p.path.z p.path.G (fun t => B (p.path.z t))
  | next {b : ℝ} {z : ℝ → Scalar Ω} {G V : ℝ → H Ω} (prior : Mesh ν δ F q e B b z G V)
      (p : Step ν δ (fun u => F (b+u)) (average e (z b))) :
      Mesh ν δ F q e B (b+δ) (stitch b z p.path.z) (stitch b G p.path.G)
        (stitch b V (fun t => B (p.path.z t - p.path.z 0)))

theorem Mesh.length (h : Mesh ν δ F q e B b z G V) (hd : 0 < δ) : δ ≤ b := by
  induction h with
  | first => exact le_rfl
  | next _ _ ih => exact ih.trans (le_add_of_nonneg_right hd.le)

theorem shift_mem (ha : 0 ≤ a) (hd : 0 ≤ δ) (hf : MemLp F 2 (volume.restrict (Icc 0 (a+δ)))) :
    MemLp (fun u => F (a+u)) 2 (volume.restrict (Icc 0 δ)) := by
  simpa only [add_sub_cancel_left] using
    Planar.Interior.Passage.shift_force ha (le_add_of_nonneg_right hd) le_rfl hf

theorem exists_mesh (dom : Domain Ω Γ) (hν : 0 < ν) (hd : 0 < δ) (q e : Scalar Ω)
    (B : Scalar Ω →L[ℝ] H Ω) {n : ℕ} (hn : 0 < n)
    (hf : MemLp F 2 (volume.restrict (Icc 0 (n * δ)))) :
    ∃ z G V, Mesh ν δ F q e B (n*δ) z G V := by
  change 1 ≤ n at hn
  induction n,hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one,one_mul] at hf ⊢
    obtain ⟨p⟩ := step_exists dom hν hd hf q
    exact ⟨_,_,_,.first p⟩
  | succ n hn ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hf ⊢
    have h := hf.mono_measure (Measure.restrict_mono_set _
      (Icc_subset_Icc_right (le_add_of_nonneg_right hd.le)))
    obtain ⟨z,G,V,H⟩ := ih h
    obtain ⟨p⟩ := step_exists dom hν hd (shift_mem (by positivity) hd.le hf) (average e (z (n*δ)))
    exact ⟨_,_,_,.next H p⟩

end SingleControl.Reset
