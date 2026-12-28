module
public import SingleControl.JointExtensionRead
public import SingleControl.JointExtensionAttains

/-! # Weak convergence of the actual vector loads for finite wall profiles -/

@[expose] public noncomputable section
namespace SingleControl.Reflection.Joint
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reset
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}
    {K L : Type} [TopologicalSpace K] [TopologicalSpace L]
    {T a b η ε : ℝ} {A : L → ℝ → ℝ} {I J : Set ℝ} {G : C(L,Signals c T)}
    {n : ℕ} {S : Finset (Fin n)} {P : Fin n → BoundaryData c} {D : Fin n → L → ℝ → ℝ}
    {w : BoundaryData c}

open SingleControl.Pulse.Cartesian SingleControl.Calibration
variable {M : ℝ}


def wallPart (dom : Domain Ω Γ) (g : Signals c T) :=
  wallMap Ω T 1 (wallSignal dom c T g)

def coefficient (dom : Domain Ω Γ) (z : X Ω) (w : BoundaryData c) :=
  ⟪tangent Ω z,insertion dom c w⟫_ℝ

theorem ListSignal.prefix (hg : ListSignal w A S P D G) (dom : Domain Ω Γ)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j))
    (y : L) {t : ℝ} (ht : t ∈ Icc 0 T) (z : X Ω) :
    prefixLoad (wallPart dom (G y)) t z =
      Pulse.primitive (A y) t * coefficient dom z w +
      ∑ j ∈ S, Pulse.primitive (D j y) t * coefficient dom z (P j) := by
  let p (r : ℝ) := A y r * coefficient dom z w
  let v (j : Fin n) (r : ℝ) := D j y r * coefficient dom z (P j)
  have hp : Continuous p := (ha.valid y).smooth.continuous.mul continuous_const
  have hv (j) : Continuous (v j) := ((hd j).valid y).smooth.continuous.mul continuous_const
  have h : prefixLoad (wallPart dom (G y)) t z =
      ∫ r in (0:ℝ)..t, p r + ∑ j ∈ S, v j r := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    have he : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset he (hg y),
      ae_restrict_of_ae_restrict_of_subset he (wallMap_ae 1 (wallSignal dom c T (G y))),
      ae_restrict_of_ae_restrict_of_subset he (wallSignal_ae dom (G y))] with r hr hw hs
    let L := (innerSL ℝ (tangent Ω z)).comp (insertion dom c)
    have hl (u : BoundaryData c) : ⟪tangent Ω z,insertion dom c u⟫_ℝ = L u := rfl
    simp only [wallPart,hw,one_mul,hs,hr,p,v,coefficient,hl]
    simp only [map_add,map_sum,map_smul,smul_eq_mul]
  rw [h,intervalIntegral.integral_add (hp.intervalIntegrable _ _)
    ((continuous_finsetSum S fun j _ => hv j).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := v) (fun j _ => (hv j).intervalIntegrable _ _)]
  simp only [p,v,intervalIntegral.integral_mul_const,Pulse.primitive]

theorem ListSignal.signalBound (hg : ListSignal w A S P D G) (y : L)
    (ha : ∀ t ∈ Icc 0 T, ‖A y t‖ ≤ M)
    (hd : ∀ j, ∀ t ∈ Icc 0 T, ‖D j y t‖ ≤ M) :
    ‖G y‖ ≤ ‖Lp.const 2 (time T) (M * ‖w‖ + ∑ j ∈ S, M * ‖P j‖)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hg y,ae_restrict_mem measurableSet_Icc,Lp.coeFn_const 2 (time T)
    (M * ‖w‖ + ∑ j ∈ S, M * ‖P j‖)] with t ht hi he
  rw [ht,he,Real.norm_eq_abs]
  refine ((norm_add_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))).trans (le_abs_self _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ha t hi) (norm_nonneg _)
  · intro j _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hd j t hi) (norm_nonneg _)

variable {f' : ℕ → Drive Ω T} {f : Drive Ω T}
    {G' : ℕ → C(L,Signals c T)} {A' : ℕ → L → ℝ → ℝ}
    {D' : ℕ → Fin n → L → ℝ → ℝ} {I' : ℕ → Set ℝ}
    {y' : ℕ → L} {y : L}

theorem ListSignal.loadLimit (dom : Domain Ω Γ) (hg : ListSignal w A S P D G)
    (ha : Cone.Background T T I A) (hd : ∀ j, Cone.Background T T I (D j))
    (hg' : ∀ m, ListSignal w (A' m) S P (D' m) (G' m))
    (ha' : ∀ m, Cone.Background T T (I' m) (A' m))
    (hd' : ∀ m j, Cone.Background T T (I' m) (D' m j))
    (hf : Tendsto f' atTop (𝓝 f))
    (hα : ∀ t ∈ Icc 0 T, Tendsto (fun m => Pulse.primitive (A' m (y' m)) t)
      atTop (𝓝 (Pulse.primitive (A y) t)))
    (hδ : ∀ j, ∀ t ∈ Icc 0 T, Tendsto (fun m => Pulse.primitive (D' m j (y' m)) t)
      atTop (𝓝 (Pulse.primitive (D j y) t))) :
    LoadLimit (fun m => Cone.Rough.wallLoad dom 1 (f' m) (G' m (y' m)))
      (Cone.Rough.wallLoad dom 1 f (G y)) := by
  intro t ht z
  obtain ⟨B,hB⟩ := load_integral ht z
  have he (g : Signals c T) (r : Drive Ω T) :
      prefixLoad (Cone.Rough.wallLoad dom 1 r g) t z =
        B (body Ω T r) + prefixLoad (wallPart dom g) t z := by
    exact (hB (body Ω T r + wallPart dom g)).symm.trans
      ((map_add B (body Ω T r) (wallPart dom g)).trans
        (congrArg (fun x => B (body Ω T r) + x) (hB (wallPart dom g))))
  simp only [he,hg.prefix dom ha hd y ht z,
    fun m => (hg' m).prefix dom (ha' m) (hd' m) (y' m) ht z]
  exact (((B.comp (body Ω T)).continuous.tendsto f).comp hf).add
    (((hα t ht).mul_const _).add
      (tendsto_finsetSum S fun j _ => (hδ j t ht).mul_const _))


end SingleControl.Reflection.Joint
