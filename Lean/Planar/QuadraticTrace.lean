module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Combining traces under finitely many linear constraints

The finite construction and dilation in the constrained range argument. A wall value can be
approximated in the kernel of all previous mixed terms. Choose a finite
set of directions, eliminate all cross terms, then use strict separation
for the compact convex hull. The analytic concentration estimate is
isolated from this purely finite proof.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set Metric
variable {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type*}

/-- Choose the traces successively, preserving both the original linear
constraint and the cancellation of mixed quadratic terms. -/
theorem cancel_mixed (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (A : V →ₗ[ℝ] Y)
    (b : ι → Y) (δ : ℝ)
    (ha : ∀ i : ι, ∀ s : Finset V, ∃ v : V, A v = 0 ∧ ‖b i - Q v v‖ < δ ∧
      ∀ w ∈ s, Q w v = 0 ∧ Q v w = 0) (s : Finset ι) :
    ∃ g : ι → V, (∀ i ∈ s, A (g i) = 0 ∧ ‖b i - Q (g i) (g i)‖ < δ) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q (g i) (g j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨g,hg,ho⟩ := ih
    obtain ⟨v,hv,hb,hm⟩ := ha k (s.image g)
    let f := fun i => if i = k then v else g i
    have same (i : ι) (hi : i ∈ s) : f i = g i :=
      by simp [f,show i ≠ k from fun h => hk (h ▸ hi)]
    have new : f k = v := by simp [f]
    refine ⟨f,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · rw [new]
        exact ⟨hv,hb⟩
      · rw [same i h]
        exact hg i h
    · intro i hi j hj hn
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (hn rfl).elim
      · rw [new,same j hj']
        exact (hm _ (Finset.mem_image_of_mem g hj')).2
      · rw [same i hi',new]
        exact (hm _ (Finset.mem_image_of_mem g hi')).1
      · rw [same i hi',same j hj']
        exact ho i hi' j hj' hn

/-- Formula for the trace with coefficients equal to the square roots
of the desired nonnegative weights. -/
theorem quadratic_sum [Fintype ι] (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (g : ι → V)
    (ho : ∀ i j : ι, i ≠ j → Q (g i) (g j) = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let z := ∑ i, Real.sqrt (w i) • g i
    Q z z = ∑ i, w i • Q (g i) (g i) := by
  classical
  dsimp only
  rw [map_sum Q,LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [map_smul Q,LinearMap.smul_apply,map_smul,smul_smul,Real.mul_self_sqrt (hw i)]
  · intro j _ h
    rw [map_smul Q,LinearMap.smul_apply,map_smul,ho i j (Ne.symm h),smul_zero,smul_zero]

/-- The nonnegative span contains the convex hull. -/
private theorem positive_weights [Fintype ι] (v : ι → Y) {y : Y}
    (hy : y ∈ convexHull ℝ (range v)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • v i) = y := by
  classical
  let S := {z : Y | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • v i) = z}
  have hi : range v ⊆ S := by
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j = i then 1 else 0,fun j => by dsimp; split <;> norm_num,?_⟩
    simp [ite_smul]
  have hc : Convex ℝ S := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ r s hr hs _
    refine ⟨fun i => r*a i + s*b i, fun i =>
      add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg hs (hb i)),?_⟩
    simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  exact convexHull_min hi hc hy

/-- The directional margin persists after perturbing each wall value
by less than δ. The convex hull then contains the ball of radius δ. -/
theorem ball_in_frame [Fintype ι] [Nonempty ι] (b v : ι → Y) {δ : ℝ}
    (hs : ∀ L : Y →L[ℝ] ℝ, ‖L‖ = 1 → ∃ i, 2*δ ≤ L (b i))
    (ha : ∀ i, ‖b i - v i‖ < δ) {y : Y} (hy : ‖y‖ < δ) :
    y ∈ convexHull ℝ (range v) := by
  by_contra h
  obtain ⟨L,c,hc,hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range v)) ((finite_range v).isClosed_convexHull ℝ) h
  have bound (i : ι) : L (v i) < L y :=
    (hc _ (subset_convexHull ℝ (range v) (mem_range_self i))).trans hl
  have hL : L ≠ 0 := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [he] using bound i
  let M := ‖L‖⁻¹ • L
  have hM : ‖M‖ = 1 := by
    rw [show M = ‖L‖⁻¹ • L from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]
  obtain ⟨i,hi⟩ := hs M hM
  have hlt : M (v i) < M y :=
    mul_lt_mul_of_pos_left (bound i) (inv_pos.mpr (norm_pos_iff.mpr hL))
  have aux (x : Y) : M x ≤ ‖x‖ := by
    have h' := M.le_opNorm x
    rw [hM,one_mul,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans h'
  have he := aux (b i - v i)
  rw [map_sub] at he
  linarith [aux y,ha i]

/-- Extract a finite family of wall values with a uniform positive margin. -/
theorem finite_frame [FiniteDimensional ℝ Y] (S : Set Y) (hne : S.Nonempty)
    (hpos : ∀ L : Y →L[ℝ] ℝ, ‖L‖ = 1 → ∃ b ∈ S, 0 < L b) :
    ∃ s : Finset (S × Ioi (0:ℝ)), s.Nonempty ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ L : Y →L[ℝ] ℝ, ‖L‖ = 1 → ∃ i : s, 2*δ ≤ L i.val.1.val := by
  classical
  let U := fun i : S × Ioi (0:ℝ) => {L : Y →L[ℝ] ℝ | 2*i.2.val < L i.1.val}
  have hop (i) : IsOpen (U i) := isOpen_lt continuous_const
    (continuous_id.clm_apply continuous_const)
  have cov : sphere (0 : Y →L[ℝ] ℝ) 1 ⊆ ⋃ i, U i := by
    intro L hL
    obtain ⟨b,hb,hl⟩ := hpos L (mem_sphere_zero_iff_norm.mp hL)
    refine mem_iUnion.mpr ⟨(⟨b,hb⟩,⟨L b/4,by change 0 < L b/4; positivity⟩),?_⟩
    change 2*(L b/4) < L b
    linarith
  obtain ⟨t,ht⟩ := (isCompact_sphere _ _).elim_finite_subcover U hop cov
  obtain ⟨b,hb⟩ := hne
  let z : S × Ioi (0:ℝ) := (⟨b,hb⟩,⟨1,zero_lt_one⟩)
  let s := insert z t
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨j,_,hj⟩ := s.exists_min_image (fun i => i.2.val) hs
  refine ⟨s,hs,j.2.val,j.2.property,?_⟩
  intro L hL
  obtain ⟨i,hi,hl⟩ := mem_iUnion₂.mp (ht (mem_sphere_zero_iff_norm.mpr hL))
  have him : i ∈ s := Finset.mem_insert_of_mem hi
  refine ⟨⟨i,him⟩,?_⟩
  change 2*i.2.val < L i.1.val at hl
  change 2*j.2.val ≤ L i.1.val
  linarith [hj i him]

/-- The concentration hypothesis asks for an approximation at one wall
point while imposing finitely many extra linear constraints. -/
def Concentrates (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (S : Set Y) : Prop :=
  ∀ (A : V →ₗ[ℝ] Y) (b : Y), b ∈ S → ∀ ε : ℝ, 0 < ε → ∀ s : Finset V,
    ∃ v : V, A v = 0 ∧ ‖b - Q v v‖ < ε ∧ ∀ w ∈ s, Q w v = 0 ∧ Q v w = 0

/-- The constrained range formula from wall concentration. The
last scaling uses homogeneity of degree two. -/
theorem range_of_concentration [FiniteDimensional ℝ Y]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] Y) (S : Set Y) (hne : S.Nonempty)
    (hpos : ∀ L : Y →L[ℝ] ℝ, ‖L‖ = 1 → ∃ b ∈ S, 0 < L b)
    (hc : Concentrates Q S) (A : V →ₗ[ℝ] Y) (y : Y) :
    ∃ v, A v = 0 ∧ Q v v = y := by
  classical
  obtain ⟨s,hs,δ,hδ,hm⟩ := finite_frame S hne hpos
  have : Nonempty s := hs.to_subtype
  let b := fun i : s => i.val.1.val
  obtain ⟨g,hg,ho⟩ := cancel_mixed Q A b δ
    (fun i => hc A (b i) i.val.1.property δ hδ) Finset.univ
  let z := fun i : s => Q (g i) (g i)
  let r := δ / (‖y‖ + 1)
  have hr : 0 < r := by unfold r; positivity
  have hy : ‖r • y‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < ‖y‖ + 1)]
    linarith
  have hin := ball_in_frame b z hm (fun i => (hg i (Finset.mem_univ _)).2) hy
  obtain ⟨w,hw,he⟩ := positive_weights z hin
  let x := ∑ i, Real.sqrt (w i) • g i
  have hx : Q x x = r • y :=
    (quadratic_sum Q g (fun i j => ho i (Finset.mem_univ _) j (Finset.mem_univ _)) w hw).trans he
  have hk : A x = 0 := by
    unfold x
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul,(hg i hi).1,smul_zero]
  refine ⟨Real.sqrt r⁻¹ • x,by rw [map_smul,hk,smul_zero],?_⟩
  rw [map_smul Q,LinearMap.smul_apply,map_smul,smul_smul,
    Real.mul_self_sqrt (inv_nonneg.mpr hr.le),hx,inv_smul_smul₀ hr.ne']

end Planar.Interior
