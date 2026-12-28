module
public import SingleControl.InteriorBridgeCorrections

/-! # The surviving mixed term after annular corrections -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

/-- Correct the two translates independently. Only the first corrected
field needs to be steady for the general interaction rule. -/
theorem corrected_pair {P : (Plane → ℝ) → Prop}
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ E → v ∈ E → P (mixed u v))
    (ha : ∀ i j, i < j → A.R j < A.r i) (hd : Disjoint s t) (hb : Buffer A (s ∪ t) ρ)
    (hy : y ∈ disk p (3*ρ)) (hz : z ∈ disk p (3*ρ)) (hO : disk p (4*ρ) ⊆ O)
    (hn : A.R n < ρ)
    (hs : ∀ i ∈ s, Supported O (A.field y i)) (ht : ∀ i ∈ t, Supported O (A.field z i))
    (hy' : E.mkQ (A.field y n) ∈ Submodule.span ℝ ((E.mkQ ∘ A.field y) '' (s : Set ℕ)))
    (hz' : E.mkQ (A.field z n) ∈ Submodule.span ℝ ((E.mkQ ∘ A.field z) '' (t : Set ℕ))) :
    P (mixed (A.field y n) (A.field z n)) := by
  obtain ⟨f,hf,hsf,hsteady,hfy⟩ := correction ha hs hy'
  obtain ⟨g,hg,hsg,_,hgz⟩ := correction ha ht hz'
  have hρ := hb.pos
  have h₃ : 0 < 3*ρ := by positivity
  have h₄ : 0 < 4*ρ := by positivity
  have h₁ := (mem_disk h₃).mp hy
  have h₂ := (mem_disk h₃).mp hz
  have hu := (A.supported y n).mono ((subdisk (A.outer n) h₄ (by linarith :
    dist (euc y) (euc p) + A.R n ≤ 4*ρ)).trans hO)
  have hv := (A.supported z n).mono ((subdisk (A.outer n) h₄ (by linarith :
    dist (euc z) (euc p) + A.R n ≤ 4*ρ)).trans hO)
  have h₆ : dist (euc y) (euc z) < 6*ρ := by
    rw [dist_comm] at h₂
    linarith [dist_triangle (euc y) (euc p) (euc z)]
  have h₆' := (dist_comm (euc z) (euc y)).trans_lt h₆
  have huf : Disjoint (tsupport (A.field y n)) (tsupport f) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,hi,h₀⟩ := hfy x hx'
    have h := hb.center i (Finset.mem_union_left _ hi)
    exact Set.disjoint_left.mp (A.same (by linarith : A.R n ≤ A.r i) y) h₀ hx
  have hvf : Disjoint (tsupport (A.field z n)) (tsupport f) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,hi,h₀⟩ := hfy x hx'
    have h := hb.center i (Finset.mem_union_left _ hi)
    exact Set.disjoint_left.mp (A.apart (by linarith :
      dist (euc y) (euc z) + A.R n ≤ A.r i)) h₀ hx
  have hug : Disjoint (tsupport (A.field y n)) (tsupport g) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j,hj,h₀⟩ := hgz x hx'
    have h := hb.center j (Finset.mem_union_right _ hj)
    exact Set.disjoint_left.mp (A.apart (by linarith :
      dist (euc z) (euc y) + A.R n ≤ A.r j)) h₀ hx
  have hfg : Disjoint (tsupport f) (tsupport g) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i,hi,h₀⟩ := hfy x hx
    obtain ⟨j,hj,h₀'⟩ := hgz x hx'
    have hne : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hj)
    rcases lt_or_gt_of_ne hne with h|h
    · have hm := hb.gap i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ hj) h
      exact Set.disjoint_left.mp (A.apart (by linarith :
        dist (euc y) (euc z) + A.R j ≤ A.r i)) h₀ h₀'
    have hm := hb.gap j (Finset.mem_union_right _ hj) i (Finset.mem_union_left _ hi) h
    exact Set.disjoint_left.mp (A.apart (by linarith :
      dist (euc z) (euc y) + A.R i ≤ A.r j)) h₀' h₀
  have hu' := (A.relocated y n).sub hsteady huf
  have hmix := hint _ _ (hu.sub hsf) (hv.sub hsg) hu' hf hg
  have hdis : Disjoint (tsupport (A.field y n - f)) (tsupport g) :=
    (Set.disjoint_union_left.mpr ⟨hug,hfg⟩).mono_left (tsupport_sub _ _)
  rwa [mixed_right hdis,mixed_left hvf] at hmix

end SingleControl.InteriorBridge.Scales
