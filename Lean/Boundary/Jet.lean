module

public import Boundary.Curl
public import Boundary.Density

/-!
# Uniqueness of jets and of solenoidal reconstruction

An H¹ jet is determined by its L² value: test a putative derivative of
zero against scalar tests in each coordinate. Their density gives zero in
L². For the uniqueness of reconstruction, the only potential-theoretic input
is the approximation of curl-free fields by gradients. Orthogonality to the
approximants then gives zero velocity and the jet argument finishes the proof.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace LocalizedBoundary.Spatial

variable {Ω : Set Plane}

theorem field_eq_zero_of_components {u : H Ω} (h : ∀ j, component Ω j u = 0) : u = 0 := by
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 2, u x i = 0 := by
    apply eventually_all.mpr
    intro i
    have hi := component_ae Ω i u
    rw [h i] at hi
    filter_upwards [hi, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx hz
    exact hx.symm.trans hz
  apply Lp.ext
  filter_upwards [hall, Lp.coeFn_zero Vec 2 (volume.restrict Ω)] with x hx hz
  exact (PiLp.ext hx).trans hz.symm

/-- The weak derivative of the zero L² field vanishes in every coordinate. -/
theorem derivative_zero (hΩ : IsOpen Ω) {u : Jet Ω} (hu : u ∈ H1 Ω)
    (h₀ : u 0 = 0) (i : Fin 2) : u i.succ = 0 := by
  apply field_eq_zero_of_components
  intro j
  rw [← Submodule.mem_bot (R := ℝ), ← testSpace_orthogonal_eq_bot hΩ,
    Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨q, hq, hk, hs, he⟩ := (mem_testSpace_iff w).mp hw
  let e : Plane → Vec := fun _ => EuclideanSpace.single j (1 : ℝ)
  have hv := hu (q • e) (hq.smul contDiff_const) hk.smul_right
    ((tsupport_smul_subset_left q e).trans hs) i
  rw [h₀, inner_zero_right, add_zero, inner_ofTest] at hv
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) hv
  filter_upwards [component_ae Ω j (u i.succ), he] with x hx hx'
  simp [e, real_inner_smul_left, EuclideanSpace.inner_single_left,
    hx, hx', mul_comm]

theorem jet_zero (hΩ : IsOpen Ω) {u : Jet Ω} (hu : u ∈ H1 Ω) (h₀ : u 0 = 0) :
    u = 0 := by
  apply PiLp.ext
  exact Fin.cases h₀ (derivative_zero hΩ hu h₀)

theorem val_injective (hΩ : IsOpen Ω) : Function.Injective (val Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  exact Subtype.ext (jet_zero hΩ u.property.1 hu)

/-- The smooth gradients used to approximate a potential may meet the wall. -/
def GradientLimit (Ω : Set Plane) (u : H Ω) : Prop :=
  ∃ q : ℕ → Plane → ℝ, ∃ h : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n),
    ∃ k : ∀ n, HasCompactSupport (q n),
      Tendsto (fun n => gradTest Ω (q n) (h n) (k n)) atTop (𝓝 u)

theorem GradientLimit.eq_zero {u : H Ω} (hg : GradientLimit Ω u)
    (hu : u ∈ Solenoidal Ω) : u = 0 := by
  obtain ⟨q, h, k, hlim⟩ := hg
  have hpair := hlim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine tendsto_nhds_unique hpair ?_
  exact tendsto_const_nhds.congr fun n => (hu (q n) (h n) (k n)).symm

/-- On a simply connected region the premise is the gradient approximation
property for curl-free fields. It is the only topological input here. -/
theorem curl_injective (hΩ : IsOpen Ω)
    (hp : ∀ u : X Ω, curl Ω u = 0 → GradientLimit Ω (val Ω u)) :
    Function.Injective (curl Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply val_injective hΩ
  rw [map_zero]
  exact (hp u hu).eq_zero (val_mem Ω u)

end LocalizedBoundary.Spatial
