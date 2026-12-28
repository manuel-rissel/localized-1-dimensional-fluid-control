module

public import SingleControl.WavePacketModes
public import SingleControl.WavePacketTrigPrimitive
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform approximation by trigonometric polynomials of sampled data -/

@[expose] public noncomputable section
namespace SingleControl.WavePacket

open Set Filter
open scoped Topology

local notation "𝕋" => AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem fourier_wave (n : ℤ) (x : ℝ) :
    fourier n (x : 𝕋) = wave n 0 x 0 := by
  rw [fourier_coe_apply, wave]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  push_cast
  field_simp
  ring

theorem trig_of_fourier_span {g : C(𝕋, ℂ)}
    (h : g ∈ Submodule.span ℂ (range (@fourier (2 * Real.pi)))) :
    ∀ z : ℂ, Trig (fun x : ℝ => (z * g (x : 𝕋)).re) := by
  refine Submodule.span_induction (p := fun h _ =>
    ∀ z : ℂ, Trig (fun x : ℝ => (z * h (x : 𝕋)).re)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨n,rfl⟩ z
    convert Trig.basic n z.re (-z.im) using 1
    funext x
    rw [fourier_wave, Complex.mul_re, wave_re, wave_im]
    simp [neg_mul, sub_eq_add_neg]
  · intro z
    simpa using Trig.basic 0 0 0
  · intro g h _ _ ig ih z
    convert Trig.add (ig z) (ih z) using 1
    funext x
    simp only [ContinuousMap.add_apply, mul_add, Complex.add_re, Pi.add_apply]
  · intro c g _ ih z
    simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] using ih (z * c)

/-- Uniform real trigonometric approximation on the angular circle. -/
theorem trig_dense (f : C(𝕋, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ p, Trig p ∧ ∀ x : ℝ, |f (x : 𝕋) - p x| ≤ ε := by
  let F : C(𝕋, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h : F ∈ (Submodule.span ℂ (range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,he'⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (Submodule.span ℂ (range (@fourier (2 * Real.pi))) : Set C(𝕋, ℂ)) from h) ε he
  refine ⟨_,trig_of_fourier_span hg 1,fun x => ?_⟩
  have hd := (ContinuousMap.dist_apply_le_dist (f := F) (g := g) (x : 𝕋)).trans he'.le
  rw [dist_eq_norm] at hd
  simpa [F] using (Complex.abs_re_le_norm _).trans hd

/-- A partition of unity giving a common sampling rule for every parameter. -/
theorem circle_sample {A : Type} (f : ℝ → A → ℝ) (hp : Function.Periodic f (2 * Real.pi))
    (hc : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ a, |f x a - f y a| ≤ ε)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (u : Fin n → C(𝕋, ℝ)),
      ∀ x a, |f x a - ∑ i, u i (x : 𝕋) * f (s i) a| ≤ δ := by
  classical
  let V (x : ℝ) := {y | ∀ a, |f x a - f y a| ≤ δ}
  let U (x : ℝ) := ((↑) : ℝ → 𝕋) '' interior (V x)
  have ho (x : ℝ) : IsOpen (U x) :=
    QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (2 * Real.pi)) _ isOpen_interior
  have hcov : univ ⊆ ⋃ x, U x := by
    intro z _
    obtain ⟨x,_,rfl⟩ := AddCircle.eq_coe_Ico z
    exact mem_iUnion.mpr ⟨x,x,mem_interior_iff_mem_nhds.mpr (hc x δ hd),rfl⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  let e := Fintype.equivFin ↥S
  let s (i : Fin (Fintype.card ↥S)) := (e.symm i).val
  have hS' : univ ⊆ ⋃ i, U (s i) := by
    intro z hz
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hS hz)
    exact mem_iUnion.mpr ⟨e ⟨x,hx⟩, by simpa [s] using h⟩
  obtain ⟨u,hu,h1,hb,_⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i => U (s i)) (fun i => ho (s i)) isCompact_univ hS'
  refine ⟨_,s,u,fun x a => ?_⟩
  have hsum : ∑ i, u i (x : 𝕋) = 1 := by
    simpa only [Finset.sum_apply, Pi.one_apply] using h1 (mem_univ (x : 𝕋))
  have he (i) : |u i (x : 𝕋) * (f x a - f (s i) a)| ≤ u i (x : 𝕋) * δ := by
    by_cases hz : u i (x : 𝕋) = 0
    · simp [hz]
    have ht : (x : 𝕋) ∈ tsupport (u i) :=
      subset_closure (show (x : 𝕋) ∈ Function.support (u i) from hz)
    obtain ⟨y,hy,hxy⟩ := hu i ht
    have hfx : f y = f x := by rw [← hp.lift_coe y, ← hp.lift_coe x, hxy]
    rw [abs_mul, abs_of_nonneg (hb i _).1, abs_sub_comm, ← hfx]
    exact mul_le_mul_of_nonneg_left ((interior_subset hy : y ∈ V (s i)) a) (hb i _).1
  calc
    _ = |∑ i, u i (x : 𝕋) * (f x a - f (s i) a)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, u i (x : 𝕋) * δ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => he i)
    _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A finite trigonometric sampling operator on uniformly equicontinuous
periodic families. No topology on the auxiliary index type is needed. -/
theorem trig_sample {A : Type} (f : ℝ → A → ℝ) (hp : Function.Periodic f (2 * Real.pi))
    (hc : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ a, |f x a - f y a| ≤ ε)
    {M : ℝ} (hm : ∀ x a, |f x a| ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (s : Fin n → ℝ) (p : Fin n → ℝ → ℝ), (∀ i, Trig (p i)) ∧
      ∀ x a, |f x a - ∑ i, p i x * f (s i) a| ≤ ε := by
  obtain ⟨n,s,u,hu⟩ := circle_sample f hp hc (half_pos he)
  let η := (ε/2) / (((n : ℝ) + 1) * (|M| + 1))
  have hη : 0 < η := by unfold η; positivity
  choose p htr hcl using fun i => trig_dense (u i) hη
  refine ⟨n,s,p,htr,fun x a => ?_⟩
  have herr : |∑ i, u i (x : 𝕋) * f (s i) a - ∑ i, p i x * f (s i) a| ≤ ε/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |u i (x : 𝕋) * f (s i) a - p i x * f (s i) a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, η * (|M| + 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hcl i x) ((hm _ _).trans ((le_abs_self M).trans
          (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _) hη.le
      _ = n * (η * (|M| + 1)) := by simp
      _ ≤ ((n : ℝ) + 1) * (η * (|M| + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε/2 := by
        rw [mul_left_comm]
        exact div_mul_cancel₀ _ (by positivity)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hu x a) herr).trans_eq (add_halves ε))

end SingleControl.WavePacket
