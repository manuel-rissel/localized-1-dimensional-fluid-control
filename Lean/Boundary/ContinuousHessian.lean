module
public import Boundary.AtlasLady
public import Boundary.Change
public import PDE.Spaces.Sobolev.Inequalities.Morrey.FiniteExponent.Embedding

/-!
# A continuous representative up to the wall

In two dimensions the scalar fourth-power estimate applies to a function
and both components of its gradient. The resulting first-order Sobolev
function of exponent four has a continuous representative on the plane
by extension and Morrey's inequality.
-/

@[expose] public section
noncomputable section
namespace LocalizedBoundary.Spatial

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Boundary
open scoped Sobolev ENNReal

variable {D : Set Vec}

private theorem weak_four (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hg : HasContDiffGraphBoundary 2 D)
    (v : DerivLp 2 2 D) (G : Fin 2 → DerivLp 2 2 D)
    (hw : ∀ i, HasWeakDerivativeOn D [i] v (G i)) :
    MemLp ⇑v (ENNReal.ofReal 4) (domainMeasure 2 D) := by
  obtain ⟨_,_,hL⟩ := atlas_lady ho hb hg
  have hd (i : Fin 2) : HasWeakDerivativeOn D [i] v (fun x => Lp.euclideanTuple G x i) := by
    apply (hw i).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [Lp.euclideanTuple_apply_ae G] with x hx using (hx i).symm
  have hi := (hL v _ (Lp.memLp _) (Lp.memLp (Lp.euclideanTuple G)) hd).1
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) (by norm_num)
    (by norm_num)).mp
  simpa [IntegrableOn,domainMeasure] using hi

private theorem four_graph (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hg : HasContDiffGraphBoundary 2 D) (U : W^{2,2}(D)) :
    ∃ V : W^{1,ENNReal.ofReal 4}(D),
      baseRepresentative V =ᵐ[domainMeasure 2 D] baseRepresentative U := by
  have : Fact (1 ≤ ENNReal.ofReal 4) := ⟨by norm_num⟩
  let v := U.val (baseIndex 2 2)
  let g (i : Fin 2) := U.val (derivIndexOfList [i] (by simp))
  let H (i j : Fin 2) := U.val (derivIndexOfList [i,j] (by simp))
  have hd (i : Fin 2) : HasWeakDerivativeOn D [i] v (g i) :=
    U.property.hasWeakDerivativeOn_list [i] (by simp)
  have hh (i j : Fin 2) : HasWeakDerivativeOn D [j] (g i) (H i j) :=
    (hd i).cancel_prefix_append_single j (U.property.hasWeakDerivativeOn_list [i,j] (by simp))
  have hv := weak_four ho hb hg v g hd
  have hfour (i : Fin 2) := weak_four ho hb hg (g i) (H i) (hh i)
  let p (i : Fin 2) := (hfour i).toLp (g i)
  have hp (i : Fin 2) : HasWeakDerivativeOn D [i] v (fun x => Lp.euclideanTuple p x i) := by
    apply (hd i).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [Lp.euclideanTuple_apply_ae p, (hfour i).coeFn_toLp] with x hx hy
    exact ((hx i).trans hy).symm
  obtain ⟨V,hV,_⟩ := exists_of_weakGradient hv (Lp.memLp (Lp.euclideanTuple p)) hp
  exact ⟨V,hV⟩

theorem h2_continuous {Ω : Set Plane} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : HasContDiffGraphBoundary 2 (region Ω)) (U : W^{2,2}(region Ω)) :
    ∃ g : Vec → ℝ, Continuous g ∧ baseRepresentative U =ᵐ[volume.restrict (region Ω)] g := by
  have : Fact (1 ≤ ENNReal.ofReal 4) := ⟨by norm_num⟩
  have op := region_open ho
  have bd := region_bounded hb
  obtain ⟨V,hV⟩ := four_graph op bd hg U
  obtain ⟨atlas,_,_⟩ := hg.exists_c1ExtensionAtlas (by norm_num) op bd
  have hp : ((2 : ℕ) : ℝ) < 4 := by norm_num
  have hpq := Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4)
  let A := finiteMorreyEmbedding (n := 2) Fact.out hp hpq
    (Extension.C1.extensionCLM (n := 2) (p := ENNReal.ofReal 4) (Ω := region Ω) V)
  exact ⟨A,A.continuous,hV.symm.trans (finiteMorreyEmbeddingOn_ae hp hpq V).symm⟩

end LocalizedBoundary.Spatial
