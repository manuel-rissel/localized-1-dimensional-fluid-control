module
public import SingleControl.DiskExplicit
public import Planar.AngularExample.Explicit
public import SingleControl.EnergyTable

/-! # The torque-free combination of the three specified vortices -/
@[expose] public noncomputable section
namespace SingleControl.Torque
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Passage Shifts WallEvolution AngularExample Dependency TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open scoped InnerProductSpace ContDiff Topology
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {a : ℝ} {z o : Plane} {w : X Ω}
local notation "μ" => volume.restrict Ω

theorem centre (g : ℝ → ℝ) (z x : Plane) :
    moveChart z (Profile.atCentre g x) = Profile.atCentre g (z+x) := by
  funext y
  change Profile.spin g (y-z + -x) = Profile.spin g (y + -(z+x))
  congr 1
  abel

theorem negative (ha : 0 < a) (z o : Plane) :
    momentum o (moveChart z (Dependency.outer a)) < 0 ∧
    momentum o (moveChart z (Dependency.middle a)) < 0 ∧
    momentum o (moveChart z (Dependency.seed a)) < 0 := by
  unfold Dependency.outer Dependency.middle Dependency.seed
  rw [centre,centre,centre]
  refine ⟨core_negative _ _ (by positivity) (by linarith),
    core_negative _ _ (by positivity) (by linarith),?_⟩
  have hp := Profile.single_moment (z + Profile.p a) o (seedCoefficient_contDiff (a/1000))
    (seedCoefficient_nonneg _) (by positivity : 0 < a/1000)
    (fun _ h => seedCoefficient_zero h) (by positivity : 0 < a/2000)
    (seedCoefficient_pos (by nlinarith [sq_pos_of_pos ha]))
  exact mul_neg_of_neg_of_pos (by norm_num) hp.2

def coefficient (a : ℝ) (z o : Plane) :=
  -((momentum o (moveChart z (Dependency.outer a)) + momentum o (moveChart z (Dependency.middle a))) /
    momentum o (moveChart z (Dependency.seed a)))

theorem coefficient_neg (ha : 0 < a) (z o : Plane) : coefficient a z o < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := negative ha z o
  exact neg_neg_of_pos (div_pos_of_neg_of_neg (add_neg h₁ h₂) h₃)

def balancedField (a : ℝ) (z o : Plane) :=
  moveChart z ((1:ℝ) • Dependency.outer a + (1:ℝ) • Dependency.middle a + coefficient a z o • Dependency.seed a)

theorem no_torque (ha : 0 < a) (z o : Plane) :
    momentum o (balancedField a z o) = 0 := by
  have H := physical_setup ha
  have h₁ := (move_inside H.outer z).mono (subset_univ _)
  have h₂ := (move_inside H.middle z).mono (subset_univ _)
  have h₃ := (move_inside H.small z).mono (subset_univ _)
  rw [balancedField,one_smul,one_smul,map_add,map_add,map_smul,
    momentum_add (h₁.add h₂) (h₃.smul _) o,momentum_add h₁ h₂ o,momentum_smul,coefficient,
    neg_mul,div_mul_cancel₀ _ (negative ha z o).2.2.ne,add_neg_cancel]

theorem profile (dom : Domain Ω Γ) (ha : 0 < a) (hi : disk z (3*a) ⊆ Ω) (o : Plane) :
    ∃ w : X Ω, ⇑(val Ω w) =ᵐ[μ] vectorEquiv ∘ balancedField a z o ∧
      LocallySaturating dom {w} ∧ circulation w = 0 ∧ moment o w = 0 ∧
      SingleControl.Interior.Controls Ω (val Ω w) := by
  have hn : (1:ℝ) * 1 * coefficient a z o ≠ 0 := by simpa using (coefficient_neg ha z o).ne
  have H := (Disk.physical ha).scale hn
  obtain ⟨w,hw,hs,hc⟩ := Disk.shifted_wall dom H hi
  have hp : Supported Ω (balancedField a z o) := by
    apply Supported.mono _ hi
    simpa only [balancedField,add_zero] using move_inside H.whole z
  have hm := jet_moments (w := w) dom hp hw
  exact ⟨w,hw,hs,hm.1,(hm.2 o).trans (no_torque ha z o),hc⟩

end SingleControl.Torque

