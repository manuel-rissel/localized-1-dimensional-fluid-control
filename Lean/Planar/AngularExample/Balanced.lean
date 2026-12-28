module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.AngularExample.Pair

/-! # A locally saturating combination with vanishing angular momentum -/

@[expose] public noncomputable section
namespace Planar.Interior.AngularExample
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

open Passage Shifts TwoDisk
open FlowAnalysis.Cutoff (seedCoefficient seedCoefficient_contDiff seedCoefficient_pos
  seedCoefficient_nonneg seedCoefficient_zero)
open Profile (atCentre angular coreCut)
open ControlFoundations.RadialCutoffs (χ_one χ_zero)
open WallEvolution
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "μ" => volume.restrict Ω
variable {a b B R r σ : ℝ} {o x y z : Plane} {O : Set Plane}
  {g : ℝ → ℝ} {u v : Plane → Plane}

/-- Concrete disjoint seed disks, so the hypotheses on the pair have witnesses
for every choice of the scale in (2.1). -/
theorem placement_exists (ha : 0 < a) : ∃ σ x y, Placement a σ x y := by
  let p := Profile.p a
  let q := p + Profile.c (a/400)
  have hr : 0 < a/1000 := by positivity
  have hd : dist (ℭ q) (ℭ p) = a/400 := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity),← sq_dist]
    simp [q,Profile.c,Profile.sq]
  have aux {x z : Plane} (h : z ∈ closed x (a/1000)) :
      dist (ℭ z) (ℭ x) ≤ a/1000 := by
    rwa [← sq_le_sq₀ dist_nonneg hr.le,← sq_dist]
  refine ⟨a/1000,p,q,hr,closed_inside p hr (by linarith),?_,?_⟩
  · intro z hz
    apply (mem_disk (by positivity)).mpr
    change dist (ℭ z) (ℭ p) < a/160
    linarith [dist_triangle (ℭ z) (ℭ q) (ℭ p),aux hz]
  · apply Set.disjoint_left.mpr
    intro z hz hy
    linarith [dist_triangle_left (ℭ q) (ℭ p) (ℭ z),aux hz,aux hy,
      dist_comm (ℭ q) (ℭ z),dist_comm (ℭ p) (ℭ z)]

def rate (a : ℝ) (o : Plane) : ℝ :=
  -momentum o (outerField a) / momentum o (middleField a)

def balanced (a σ : ℝ) (o x y : Plane) : Plane → Plane :=
  outerField a + rate a o • middleField a + innerField σ x y

theorem outer_negative (ha : 0 < a) (o : Plane) :
    momentum o (outerField a) < 0 := core_negative 0 o (by positivity) (by linarith)

theorem middle_negative (ha : 0 < a) (o : Plane) :
    momentum o (middleField a) < 0 :=
  core_negative (Profile.c a) o (by positivity) (by linarith)

theorem rate_negative (ha : 0 < a) (o : Plane) : rate a o < 0 :=
  div_neg_of_pos_of_neg (neg_pos.mpr (outer_negative ha o)) (middle_negative ha o)

theorem Placement.balanced_setup (h : Placement a σ x y) (ha : 0 < a) (o : Plane) :
    Setup (disk 0 (3*a)) a (Centres.p a) (a/8) (a/20) (2*a) 1 (rate a o)
      (outerField a) (rate a o • middleField a) (innerField σ x y) := by
  have hs : (1:ℝ) * rate a o * 1 ≠ 0 := by simpa using (rate_negative ha o).ne
  simpa only [one_smul,one_mul,mul_one] using (h.setup ha).scale hs

theorem Placement.balance (h : Placement a σ x y) (ha : 0 < a) (o : Plane) :
    momentum o (balanced a σ o x y) = 0 := by
  have H := h.balanced_setup ha o
  have hm := H.middleL.mono H.inside
  have hc := H.smallL.mono H.inside
  rw [balanced,momentum_add (H.outer.add hm) hc,momentum_add H.outer hm,
    momentum_smul,h.cancel,rate,div_mul_cancel₀ _ (middle_negative ha o).ne]
  ring

end Planar.Interior.AngularExample
