module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Overlap.Limit
public import Planar.TwoDisk.Fields
public import FlowAnalysis.PhysicalStress
public import FlowAnalysis.LinearizedVorticity
public import FlowAnalysis.VortexTransport

/-! # The shrinking lens argument, spanning all smooth symmetric stresses

The three tangent directions on page 42 reduce a symmetric tensor to
three scalar tests. Each coefficient is compactly supported in the same
open set. The resulting pairing with a locally integrable function
vanishes also for the curl of a mixed velocity interaction.
-/

@[expose] public noncomputable section
namespace Planar.Overlap
open Set MeasureTheory FlowAnalysis
open PhysicalStress (stressDivergence mixedStress directional)
open GlobalVectorCalculus (planarCurl planarCurl_contDiff)
open Planar.Interior.TwoDisk (Supported)
open scoped ContDiff
set_option maxHeartbeats 600000

variable {D : Set Plane} {H : Plane → ℝ} {S T : Entry → Plane → ℝ}

private theorem compact_curl (hc : ∀ j, HasCompactSupport (S j)) :
    HasCompactSupport (planarCurl (stressDivergence S)) := by
  have h₁ : HasCompactSupport (fun x => (stressDivergence S x).1) :=
    ((hc .nn).fderiv_apply ℝ (1,0)).add ((hc .ne).fderiv_apply ℝ (0,1))
  have h₂ : HasCompactSupport (fun x => (stressDivergence S x).2) :=
    ((hc .ne).fderiv_apply ℝ (1,0)).add ((hc .ee).fderiv_apply ℝ (0,1))
  exact (h₂.fderiv_apply ℝ (1,0)).sub (h₁.fderiv_apply ℝ (0,1))

private theorem stress_add (hs : ∀ j, ContDiff ℝ ∞ (S j)) (ht : ∀ j, ContDiff ℝ ∞ (T j)) :
    stressDivergence (S + T) = fun x => stressDivergence S x + stressDivergence T x := by
  funext x
  have h (j : Entry) := PhysicalStress.directional_add
    ((hs j).differentiable (by simp) x) ((ht j).differentiable (by simp) x)
  ext <;> simp only [stressDivergence,Pi.add_def,h,Prod.fst_add,Prod.snd_add] <;> ring

private theorem pair_add (hi : LocallyIntegrable H volume)
    (hs : ∀ j, ContDiff ℝ ∞ (S j)) (hc : ∀ j, HasCompactSupport (S j))
    (ht : ∀ j, ContDiff ℝ ∞ (T j)) (hk : ∀ j, HasCompactSupport (T j)) :
    (∫ x, H x * planarCurl (stressDivergence (S + T)) x) =
      (∫ x, H x * planarCurl (stressDivergence S) x) +
      (∫ x, H x * planarCurl (stressDivergence T) x) := by
  have ha := PhysicalStress.stressDivergence_contDiff hs
  have hb := PhysicalStress.stressDivergence_contDiff ht
  simp only [stress_add hs ht,GlobalVectorCalculus.planarCurl_add ha hb,mul_add]
  exact integral_add
    (hi.integrable_smul_right_of_hasCompactSupport (planarCurl_contDiff ha).continuous
      (compact_curl hc))
    (hi.integrable_smul_right_of_hasCompactSupport (planarCurl_contDiff hb).continuous
      (compact_curl hk))

/-- The normals are chosen so their positive quarter turns are the
two coordinate vectors and the unit vector on the positive diagonal. -/
theorem decomposition (S : Entry → Plane → ℝ) :
    S = (target (0,-1) (S .nn - S .ne) + target (1,0) (S .ee - S .ne)) +
      target (Real.sqrt (1/2),-Real.sqrt (1/2)) (S .ne + S .ne) := by
  funext j x
  have h : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  cases j <;> simp only [Pi.add_apply,Pi.sub_apply,target,projection,neg_sq,mul_neg,
    ← pow_two,neg_neg,h] <;> ring

theorem tensor_span (hi : LocallyIntegrable H volume)
    (h : ∀ n : Plane, sq n = 1 → ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∫ x, H x * planarCurl (stressDivergence (target n φ)) x) = 0)
    (S : Entry → Plane → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (S j))
    (hc : ∀ j, HasCompactSupport (S j)) (hd : ∀ j, tsupport (S j) ⊆ D) :
    (∫ x, H x * planarCurl (stressDivergence S) x) = 0 := by
  let a : Plane := (0,-1)
  let b : Plane := (1,0)
  let c : Plane := (Real.sqrt (1/2),-Real.sqrt (1/2))
  have ha : sq a = 1 := by norm_num [a,sq]
  have hb : sq b = 1 := by norm_num [b,sq]
  have hq : Real.sqrt (1/2) ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hcs : sq c = 1 := by norm_num [c,sq,neg_sq,hq]
  let f := S .nn - S .ne
  let g := S .ee - S .ne
  let k := S .ne + S .ne
  have hf : ContDiff ℝ ∞ f := (hs .nn).sub (hs .ne)
  have hg : ContDiff ℝ ∞ g := (hs .ee).sub (hs .ne)
  have hk : ContDiff ℝ ∞ k := (hs .ne).add (hs .ne)
  have cf : HasCompactSupport f := (hc .nn).sub (hc .ne)
  have cg : HasCompactSupport g := (hc .ee).sub (hc .ne)
  have ck : HasCompactSupport k := (hc .ne).add (hc .ne)
  have ef := h a ha f hf cf ((tsupport_sub _ _).trans (union_subset (hd .nn) (hd .ne)))
  have eg := h b hb g hg cg ((tsupport_sub _ _).trans (union_subset (hd .ee) (hd .ne)))
  have ek := h c hcs k hk ck ((tsupport_add _ _).trans (union_subset (hd .ne) (hd .ne)))
  have sf (j : Entry) : ContDiff ℝ ∞ (target a f j) := hf.mul contDiff_const
  have sg (j : Entry) : ContDiff ℝ ∞ (target b g j) := hg.mul contDiff_const
  have sk (j : Entry) : ContDiff ℝ ∞ (target c k j) := hk.mul contDiff_const
  have tf (j : Entry) : HasCompactSupport (target a f j) := cf.mul_right
  have tg (j : Entry) : HasCompactSupport (target b g j) := cg.mul_right
  have tk (j : Entry) : HasCompactSupport (target c k j) := ck.mul_right
  have e : S = (target a f + target b g) + target c k := decomposition S
  rw [e,pair_add (S := target a f + target b g) hi
    (fun j => (sf j).add (sg j)) (fun j => (tf j).add (tg j)) sk tk,
    pair_add hi sf tf sg tg,ef,eg,ek,add_zero,add_zero]

private theorem mixed_support (u v : Plane → Plane) (j : Entry) :
    Function.support (mixedStress u v j) ⊆ Function.support u := by
  intro x hx
  by_contra hn
  have he : u x = 0 := not_not.mp hn
  apply hx
  cases j <;> simp [mixedStress,LensRotation.mixedEntry,he]

theorem mixed_pairing (hi : LocallyIntegrable H volume)
    (h : ∀ n : Plane, sq n = 1 → ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∫ x, H x * planarCurl (stressDivergence (target n φ)) x) = 0)
    {u v : Plane → Plane} (hu : Supported D u) (hv : Supported D v) :
    (∫ x, H x * Planar.Interior.TwoDisk.mixed u v x) = 0 := by
  have he : stressDivergence (mixedStress u v) = CoreTransportSobolev.physicalMixed u v :=
    funext fun x => PhysicalStress.mixedStress_divergence_of_solenoidal
      (hu.smooth.differentiable (by simp) x) (hv.smooth.differentiable (by simp) x)
      (hu.sol x) (hv.sol x)
  have hm : planarCurl (stressDivergence (mixedStress u v)) = Planar.Interior.TwoDisk.mixed u v := by
    rw [he]
    exact funext (LinearizedVorticity.planarCurl_physicalMixed_of_solenoidal hu.smooth hv.smooth
      hu.sol hv.sol)
  rw [← hm]
  exact tensor_span hi h _ (VortexTransport.mixedStress_contDiff hu.smooth hv.smooth)
    (fun j => hu.compact.mono (mixed_support u v j))
    (fun j => (closure_mono (mixed_support u v j)).trans hu.inside)

end Planar.Overlap
