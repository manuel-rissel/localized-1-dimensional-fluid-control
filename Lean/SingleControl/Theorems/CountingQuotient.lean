module

public import SingleControl.Theorems.CountingFields
public import SingleControl.Theorems.CountingAlgebra
public import Planar.TorusRotation.Duality

/-! # The scalar quotient and the contradiction on disjoint disks -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior TwoDisk
open FlowAnalysis.GlobalVectorCalculus (planarCurl planarCurl_contDiff planarCurl_tsupport_subset)
open scoped Topology Function ContDiff
local notation "Field" => Plane → Plane

variable {ι : Type*} {O : Set Plane} {D : ι → Set Plane}
  {u v : ι → (Field)} {w z : Field} {b : Plane → ℝ}
  {M : Submodule ℝ (Scalar O)}

/-- Membership for an actual scalar function, independent of the choice of
representative of its L² class. -/
def Member (M : Submodule ℝ (Scalar O)) (b : Plane → ℝ) : Prop :=
  ∃ f ∈ M, ⇑f =ᵐ[volume.restrict O] b

theorem member_iff {f : Scalar O} (h : ⇑f =ᵐ[volume.restrict O] b) :
    Member M b ↔ M.mkQ f = 0 := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨?_,fun hf => ⟨_,hf,h⟩⟩
  rintro ⟨g,hg,he⟩
  rwa [Lp.ext (h.trans he.symm)]

theorem curl_rep (hw : Supported O w) :
    ∃ f : Scalar O, ⇑f =ᵐ[volume.restrict O] planarCurl w := by
  have hm : MemLp (planarCurl w) 2 (volume.restrict O) :=
    (planarCurl_contDiff hw.smooth).continuous.memLp_of_hasCompactSupport
      (hw.compact.of_isClosed_subset (isClosed_tsupport _) (planarCurl_tsupport_subset w))
  exact ⟨_,hm.coeFn_toLp⟩

theorem mixed_rep (hw : Supported O w) (hz : Supported O z) :
    ∃ f : Scalar O, ⇑f =ᵐ[volume.restrict O] mixed w z := by
  have hm : MemLp (mixed w z) 2 (volume.restrict O) :=
    (Planar.TorusCriterion.mixed_smooth hw.smooth hz.smooth).continuous.memLp_of_hasCompactSupport
      (hz.compact.of_isClosed_subset (isClosed_tsupport _) (Planar.TorusCriterion.mixed_support w z))
  exact ⟨_,hm.coeFn_toLp⟩

private theorem weighted_curl (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (a : ι → ℝ) (s : Finset ι) :
    planarCurl (∑ i ∈ s, a i • u i) = ∑ i ∈ s, a i • planarCurl (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_smul] using TwoDisk.curl_smul (0:ℝ) (0 : Field)
  | @insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, a j • u j) := by
      rw [show (∑ j ∈ s, a j • u j) = fun x => ∑ j ∈ s, a j • u j x by
        funext x; simp only [Finset.sum_apply,Pi.smul_apply]]
      exact ContDiff.sum fun j _ => (contDiff_const (c := a j)).smul (hu j)
    have ha : ContDiff ℝ ∞ (a i • u i) := contDiff_const.smul (hu i)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,TwoDisk.curl_add ha hs,
      TwoDisk.curl_smul,ih]

theorem weighted_iff [Fintype ι] {f : ι → Scalar O} {g : ι → Plane → ℝ}
    (h : ∀ i, ⇑(f i) =ᵐ[volume.restrict O] g i) (a : ι → ℝ) :
    Member M (∑ i, a i • g i) ↔ ∑ i, a i • M.mkQ (f i) = 0 := by
  have he : ⇑(∑ i, a i • f i) =ᵐ[volume.restrict O] ∑ i, a i • g i := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => ?_)
    filter_upwards [Lp.coeFn_smul (a i) (f i),h i] with x hx hy
    rw [hx,Pi.smul_apply,hy,Pi.smul_apply]
  rw [member_iff he,map_sum]
  simp only [map_smul]

/-- Equation (mix) in scalar coordinates for smooth tests. -/
def Interaction (M : Submodule ℝ (Scalar O)) : Prop :=
  ∀ w z, Supported O w → Supported O z → Steady w →
    Member M (planarCurl w) → Member M (planarCurl z) → Member M (mixed w z)

/-- If all disks carry a failing steady pair, the two families of
vorticities impose at least as many constraints as there are disks. -/
theorem pair_bound [Fintype ι] [Module.Finite ℝ (Scalar O ⧸ M)]
    (hm : Interaction M) (hD : ∀ i, D i ⊆ O) (hd : Pairwise (Disjoint on D))
    (hu : ∀ i, Supported (D i) (u i)) (hv : ∀ i, Supported (D i) (v i))
    (hs : ∀ i, Steady (u i)) (ht : ∀ i, Steady (v i))
    (hbad : ∀ i, ¬Member M (mixed (u i) (v i))) :
    Fintype.card ι ≤ 2 * Module.finrank ℝ (Scalar O ⧸ M) := by
  by_contra! hc
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  have hu' (i : ι) := (hu i).mono (hD i)
  have hv' (i : ι) := (hv i).mono (hD i)
  choose U hU using fun i => curl_rep (hu' i)
  choose V hV using fun i => curl_rep (hv' i)
  choose d hd' using fun i => mixed_rep (hu' i) (hv' i)
  obtain ⟨a,σ,_,_,ha,hσ,hn⟩ := signed_kernel (M.mkQ ∘ U) (M.mkQ ∘ V) (M.mkQ ∘ d)
    (fun i => (member_iff (hd' i)).not.mp (hbad i)) hc
  have h₁ := sum_steady hD hd hu hs a Finset.univ
  have h₂ := sum_steady hD hd hv ht (fun i => a i * σ i) Finset.univ
  have h₃ := hm _ _ h₁.1 h₂.1 h₁.2.1
  rw [weighted_curl (fun i => (hu i).smooth),weighted_curl (fun i => (hv i).smooth),
    weighted_iff hU,weighted_iff hV,diagonal hd hu hv hs ht,weighted_iff hd'] at h₃
  exact hn (h₃ ha hσ)

end SingleControl.Counting
