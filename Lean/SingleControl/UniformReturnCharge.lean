module
public import SingleControl.UniformReturnLeading
public import SingleControl.UniformReturnCommon

/-! Additive forcing cost and comparison labels for an ideal trajectory. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}

def view (dom : Domain Ω Γ) (Q : Data Ω) := energy Ω (state dom Q)

theorem view_add (dom : Domain Ω Γ) (P Q : Data Ω) :
    view dom (P+Q) = view dom P + view dom Q := by
  unfold view state
  rw [Prod.fst_add,map_add,map_add]

theorem view_sub (dom : Domain Ω Γ) (P Q : Data Ω) :
    view dom (P-Q) = view dom P - view dom Q := by
  unfold view state
  rw [Prod.fst_sub,map_sub,map_sub]

theorem view_smul (dom : Domain Ω Γ) (r : ℝ) (Q : Data Ω) :
    view dom (r • Q) = r • view dom Q := by
  unfold view state
  rw [Prod.smul_fst,map_smul,map_smul]

def charge (h C s t : ℝ) (q : Parameters Ω l L R T) : ℝ :=
  h * (2 * ((∫ u in s..t, ‖q.F u‖^2) + (t-s)*C^2))

theorem charge_nonneg (hh : 0 < h) (hst : s ≤ t) (q : Parameters Ω l L R T) :
    0 ≤ charge h C s t q :=
  mul_nonneg hh.le (mul_nonneg (by norm_num) (add_nonneg
    (intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hst) (sq_nonneg _))))

theorem charge_add {r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    charge (Ω := Ω) (l := l) (L := L) (R := R) (T := T) h C s t =
    charge h C s r + charge h C r t := by
  funext q
  have hi : IntegrableOn (fun u => ‖q.F u‖^2) (Icc (0:ℝ) T) :=
    q.mem.integrable_norm_pow (by norm_num)
  have hi' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      IntervalIntegrable (fun u => ‖q.F u‖^2) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hi.mono_set (Icc_subset_Icc hx hy))
  simp only [charge,Pi.add_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi' hs hsr (hrt.trans ht)) (hi' (hs.trans hsr) hrt ht)]
  ring

abbrev Labels (Ω : Set Plane) (l L R T : ℝ) (J : Type) :=
  ℝ → Parameters Ω l L R T → Solenoidal Ω → J

variable {j : Labels Ω l L R T J}

def Matches (j : Labels Ω l L R T J) (N : C(J,ℝ)) (B : Set (Solenoidal Ω)) (M : ℝ) :=
  ∀ α : ℝ, |α| ≤ M → ∀ q, ∀ x ∈ B, N (j α q x) = q.ν

def target (dom : Domain Ω Γ) (j : Labels Ω l L R T J) (p : Curve Ω J)
    (u : ℝ) : Family Ω l L R T :=
  fun α q x => view dom (p.q (u,j α q x))

end Bounded
end SingleControl.UniformReturn
