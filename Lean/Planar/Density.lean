module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Boundary.VelocityBasis
public import Boundary.MomentumJet
public import Boundary.Free
public import Mathlib.Tactic

/-!
# From zero circulation to energy density

We work with weak velocity jets and with the energy space of
tangent solenoidal velocities. Compactly supported stream functions produce
zero-circulation jets. Orthogonality to their velocities forces a weak
potential and hence vanishing in the tangent space.
-/

@[expose] public section
noncomputable section
namespace Planar.Interior
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped InnerProductSpace Topology

variable {Ω Γ : Set Plane}

/-- Forget the weak derivatives, retaining the divergence and normal condition. -/
def energy (Ω : Set Plane) : X Ω →L[ℝ] Solenoidal Ω :=
  (val Ω).codRestrict (Solenoidal Ω) (val_mem Ω)

/-- The circulation of a tangent H¹ jet, computed from its weak curl. -/
def circulation (z : X Ω) : ℝ := ∫ x in Ω, curl Ω z x

/-- Integrate each component derivative against a constant field. -/
theorem compact_derivative {φ : Plane → Vec} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (i j : Fin 2) :
    (∫ x in Ω, fderiv ℝ φ x (axis i) j) = 0 := by
  have h := test_parts hφ hk hs i
    (ψ := fun _ => (EuclideanSpace.single j (1 : ℝ) : Vec)) contDiff_const
  simpa [EuclideanSpace.inner_single_left] using h

/-- The integral of the weak curl of a compactly supported test vanishes. -/
theorem compact_jet (dom : Domain Ω Γ) {φ : Plane → Vec}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hd : ∀ x, divergence φ x = 0) :
    ∃ z : X Ω, (⇑(val Ω z) =ᵐ[volume.restrict Ω] φ) ∧ circulation z = 0 := by
  obtain ⟨z,hz,hD⟩ := test_jet dom.isOpen hφ hk hs hd
  refine ⟨z,hz,?_⟩
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt dom.bounded.isCompact_closure.measure_lt_top).ne
  let d (i j : Fin 2) := component Ω j (z.val i.succ)
  have hint (i j : Fin 2) : Integrable (d i j) (volume.restrict Ω) :=
    (Lp.memLp (d i j)).integrable (by norm_num)
  have hd0 (i j : Fin 2) : (∫ x in Ω, d i j x) = 0 := by
    refine (integral_congr_ae ?_).trans (compact_derivative hφ hk hs i j)
    filter_upwards [component_ae Ω j (z.val i.succ),hD i] with x hx hdx
    exact hx.trans (congrArg (fun v : Vec => v j) hdx)
  have he : ⇑(curl Ω z) =ᵐ[volume.restrict Ω] fun x => d 0 1 x - d 1 0 x :=
    Lp.coeFn_sub (d 0 1) (d 1 0)
  unfold circulation
  rw [integral_congr_ae he, integral_sub (hint 0 1) (hint 1 0), hd0, hd0, sub_zero]
/-- Every rotated test gradient is the value of such a jet. The
support calculation adapts the one in Boundary.VorticityTests. -/
theorem test_stream (dom : Domain Ω Γ) (q : TestSpace Ω) :
    ∃ z : X Ω, val Ω z = turnField Ω (testGrad Ω q) ∧ circulation z = 0 := by
  obtain ⟨hp,k,hs,_⟩ := representative_represents q
  let φ := turn ∘ gradient (representative Ω q)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := turn.contDiff.comp (smooth_gradient hp)
  have hk : HasCompactSupport φ := (compact_gradient k).comp_left (map_zero turn)
  have hs' : tsupport φ ⊆ Ω := by
    apply (tsupport_comp_subset (map_zero turn) _).trans
    change tsupport (gradMap ∘ fderiv ℝ (representative Ω q)) ⊆ Ω
    exact (tsupport_comp_subset (map_zero gradMap) _).trans ((tsupport_fderiv_subset ℝ).trans hs)
  obtain ⟨z,hz,hcirc⟩ := compact_jet dom hφ hk hs' (divergence_turn_gradient hp)
  refine ⟨z,?_,hcirc⟩
  apply Lp.ext
  filter_upwards [hz,turnField_ae (testGrad Ω q),gradTest_ae Ω (representative Ω q) hp k]
    with x hx hy hg
  change testGrad Ω q x = _ at hg
  rw [hy,hg]
  exact hx

/-- It suffices that A contain the kernel of circulation, which is closed in H¹. -/
theorem energy_dense (dom : Domain Ω Γ) (A : Submodule ℝ (X Ω))
    (ha : ∀ z : X Ω, circulation z = 0 → z ∈ A) :
    Dense (A.map (energy Ω).toLinearMap : Set (Solenoidal Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  apply (Submodule.mem_bot ℝ).mpr
  apply Subtype.ext
  apply GradientLimit.eq_zero _ u.property
  apply dom.weakPotential
  intro q
  obtain ⟨z,hz,hc⟩ := test_stream dom q
  rw [← hz,real_inner_comm]
  exact hu (energy Ω z) ⟨z,ha z hc,rfl⟩

end Planar.Interior
