module
public import SingleControl.Theorems.TorqueBounds
public import SingleControl.UniformReturnCoast

/-! # Kinetic comparison uniform over the entire force ball -/

@[expose] public noncomputable section
namespace SingleControl.Theorems.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample DiskControl
open SingleControl.Energy
open SingleControl.UniformReturn SingleControl.UniformReturn.Bounded
open scoped Topology InnerProductSpace ContDiff

variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {o : Plane} {R : ℝ}
variable {U V : Data Ω} {K l L T ν a b h m d M : ℝ}

variable {A B : ℝ} {k : VelocityInterpolation Ω K}

/-- For the exact launch the initial difference vanishes. The factor of
the squared L² forcing norm is the interval length. -/
theorem free_estimate (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K)
    (hl : 0 < l) (hab : Window T a b) (q : Parameters Ω l L R T)
    {W : ℝ → Data Ω} {r : ℝ → Scalar Ω} (hw : Continuous W) (hr : Continuous r)
    (hd : ∀ t, HasDerivAt (fun s => (W s).1) (r t) t)
    (hv : ∀ t ∈ Icc 0 (b-a), W t ∈ valid dom)
    (hA : 0 ≤ A)
    (hg : ∀ t ∈ Icc 0 (b-a), Growth k q.ν (2*(A/(b-a))) (state dom (W t)))
    (hx : ∀ t ∈ Icc 0 (b-a), ‖required dom q.ν W r t‖ ≤ B) :
    dist (idle dom hl a b q (view dom (W 0))) (view dom (W (b-a))) ^ 2 ≤
      Real.exp (1+2*A) * ((b-a) * (2*(R^2 + (b-a)*B^2))) := by
  have hh := sub_pos.mpr hab.2.1
  obtain ⟨s,hs⟩ := idle_end dom hl hab q (view dom (W 0))
  have hf := shift_force hab.1 hab.2.1.le hab.2.2 q.mem
  have hm := required_mem dom q.ν (b-a) hw hr
  have ht := track s (reference dom q.ν (b-a) hw hr hd hv) dom k hh
    (show 0 ≤ 2*(A/(b-a)) by positivity) hf hm hg hh.le
  have hc := square_mass hf (hf.sub hm) hh.le (C := B) (by
    intro t ht'
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hx t ht')))
  have he := ((part_cost q.mem hab).1.trans_le (part_cost q.mem hab).2).trans q.mass
  have h₀ : (view dom (W 0)).val = curlVelocity dom (W 0).1 := rfl
  have hp : (b-a)*((b-a)⁻¹+2*(A/(b-a))) = 1+2*A := by field_simp
  rw [hs,h₀,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,hp] at ht
  rw [dist_eq_norm]
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by norm_num))) hh.le)
      (Real.exp_pos _).le)

theorem Circular.track (p : Circular dom o U V)
    (hu : Dominated dom k A U) (hv : Dominated dom k B V)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l)
    (hab : Window T a b) (hh' : b-a ≤ 1) (q : Parameters Ω l L R T)
    (hm : |m| ≤ M) (hd : |d| ≤ 2*M) :
    dist (idle dom hl a b q (view dom (ramp U V q.ν (b-a) d m)))
      (view dom (ramp U V q.ν (b-a) d (m+d))) ^ 2 ≤
      Real.exp (1+2*cost l M A B) * ((b-a)*(2*(R^2+(b-a)*loadSize dom V L M ^ 2))) := by
  have hh := sub_pos.mpr hab.2.1
  have hn := hl.trans_le q.band.1
  have h₀ := cost_nonneg hl ((abs_nonneg _).trans hm) hA hB
  have ht := free_estimate dom k hl hab q (line_continuous U V q.ν (b-a) d m)
    (continuous_const (y := (q.ν * (d/(q.ν*(b-a)))) • V.1))
    (ramp_deriv hn hh U V d m) (fun _ _ => p.valid _ _ _ _) h₀
    (fun _ ht => growth_line hu hv hA hB hl q.band.1 hh hh' ht hm hd)
    (fun _ ht => p.load_bound hn q.band.2 hh ht hm hd)
  rwa [line_start,line_end hh] at ht

end SingleControl.Theorems.Torque
