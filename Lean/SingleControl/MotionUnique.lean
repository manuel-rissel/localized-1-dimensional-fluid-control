module
public import SingleControl.MotionUniqueEstimate

/-!
# Uniqueness of the physical one-profile motion

All equalities concern the physical interval and respect the regularity of
the data. In particular the initial velocity need not have an L² curl,
and weak derivative representatives are identified almost everywhere.
-/

@[expose] public noncomputable section
namespace SingleControl.Wall.Kinetic
open LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology

variable {Ω Γ : Set Plane}


theorem Ambient.zero {G : H Ω} (h : Ambient 0 G) (ho : IsOpen Ω) : G = 0 := by
  apply field_eq_zero_of_components
  intro i
  rw [← Submodule.mem_bot (R := ℝ),← testSpace_orthogonal_eq_bot ho,
    Submodule.mem_orthogonal]
  intro z hz
  obtain ⟨q,hq,hk,_,he⟩ := (mem_testSpace_iff z).mp hz
  have hp := h i q hq hk
  unfold Parts at hp
  have hu : (∫ x in Ω, (0 : Scalar Ω) x * fderiv ℝ q x (axis i)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  rw [hu,eq_neg_iff_add_eq_zero,zero_add] at hp
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) hp
  filter_upwards [component_ae Ω i G,he] with x hx h'
  simp [hx,h',mul_comm]

end SingleControl.Wall.Kinetic

namespace SingleControl.Wall.Motion
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Planar.InletProof SingleControl.Inlet
open Set Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ} (m n : Motion p φ ν T F α)

/-- Physical velocities coincide at every time for the same initial velocity,
external force, viscosity, wall amplitudes, and prescribed spatial profiles. -/
theorem unique (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (h₀ : m.U 0 = n.U 0) : EqOn m.U n.U (Icc 0 T) := by
  obtain ⟨C,hC⟩ := Kinetic.scalar_lady dom
  obtain ⟨K,⟨l⟩⟩ := dom.velocity_interpolation
  intro t ht
  have he := m.stability n dom hν hf hC l t ht
  rw [h₀,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
  have hi : 0 ≤ ∫ s in (0:ℝ)..t, ν/2 * ‖m.vort s - n.vort s‖^2 :=
    intervalIntegral.integral_nonneg ht.1 (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
  have hq : ‖m.U t - n.U t‖^2 ≤ 0 := (le_add_of_nonneg_right hi).trans he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m.U t - n.U t)]))

theorem unique_jet (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (h₀ : m.U 0 = n.U 0) : EqOn m.u n.u (Ioc 0 T) := by
  intro t ht
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply jet_zero dom.isOpen ((H1 Ω).sub_mem (m.u t).property (n.u t).property)
  rw [PiLp.sub_apply,m.value t ht,n.value t ht,m.unique n dom hν hf h₀ (Ioc_subset_Icc_self ht),
    sub_self]

theorem unique_vort (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (h₀ : m.U 0 = n.U 0) : EqOn m.vort n.vort (Ioc 0 T) := by
  intro t ht
  rw [← (isCurl_iff _ _).mp (m.curl t ht),← (isCurl_iff _ _).mp (n.curl t ht),
    m.unique_jet n dom hν hf h₀ ht]

theorem unique_Dvort (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (h₀ : m.U 0 = n.U 0) (i : Fin 2) :
    m.Dvort i =ᵐ[volume.restrict (Ioo 0 T)] n.Dvort i := by
  filter_upwards [m.vort_difference n,ae_restrict_mem measurableSet_Ioo] with t hd ht
  rw [m.unique_vort n dom hν hf h₀ (Ioo_subset_Ioc_self ht),sub_self] at hd
  have he := sub_eq_zero.mp (hd.zero dom.isOpen)
  apply Lp.ext
  filter_upwards [m.vortGradient_ae t,n.vortGradient_ae t] with x hm hn
  rw [← hm i,← hn i,he]

/-- Uniqueness in the physical solution class, including all derivative fields. -/
theorem unique_fields (dom : Domain Ω Γ) (hν : 0 < ν) (hf : MemLp F 2 (volume.restrict (Ioo 0 T)))
    (h₀ : m.U 0 = n.U 0) :
    EqOn m.U n.U (Icc 0 T) ∧ EqOn m.u n.u (Ioc 0 T) ∧ EqOn m.vort n.vort (Ioc 0 T) ∧
    ∀ i, m.Dvort i =ᵐ[volume.restrict (Ioo 0 T)] n.Dvort i :=
  ⟨m.unique n dom hν hf h₀,m.unique_jet n dom hν hf h₀,m.unique_vort n dom hν hf h₀,
    m.unique_Dvort n dom hν hf h₀⟩

end SingleControl.Wall.Motion

namespace SingleControl.Wall
open LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl Set MeasureTheory

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}
  {ν T : ℝ} {F : ℝ → H Ω} {α : ℝ → ℝ}

/-- The endpoint in the strong space is uniquely determined by the physical data. -/
theorem Ends.unique {x : H Ω} {y z : X Ω} (hy : Ends p φ ν T x F α y) (hz : Ends p φ ν T x F α z)
    (dom : Domain Ω Γ) (hν : 0 < ν) (hT : 0 ≤ T)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) : y = z := by
  obtain ⟨m,h₀,h₁⟩ := hy
  obtain ⟨n,h₂,h₃⟩ := hz
  apply val_injective dom.isOpen
  rw [← h₁,← h₃]
  exact m.unique n dom hν hf (h₀.trans h₂.symm) (right_mem_Icc.mpr hT)

end SingleControl.Wall
