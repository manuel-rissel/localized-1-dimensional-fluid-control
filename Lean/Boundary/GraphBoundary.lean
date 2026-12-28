module

public import Boundary.Arc
public import Boundary.VectorEquiv

/-!
# A smooth defining function gives a graph boundary

Take the derivative of the chart consisting of the defining function
and tangential projection. In these linear coordinates, the derivative
of the defining function at the centre is the first projection.
Strict differentiability therefore orders nearby points on each normal
line by the value of the defining function. The inverse chart supplies
the zero on that line. Negating the first coordinate puts the interior
above the graph.
-/

@[expose] public section
noncomputable section

namespace LocalizedBoundary
open Set Filter Spatial
open scoped Topology ContDiff

local notation "TangentLine" => EuclideanSpace ℝ (Fin 1)

/-- The planar, order-two specialization of PDEAtlas's
'HasContDiffGraphBoundary' (PDEAtlas Team, Apache 2.0). -/
def GraphBoundary (Ω : Set Vec) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ e : Vec ≃L[ℝ] (TangentLine × ℝ), ∃ g : TangentLine → ℝ,
      ∃ s : Set TangentLine, IsOpen s ∧ (e x).1 ∈ s ∧ ContDiffOn ℝ (2 : ℕ∞) g s ∧
        (e x).2 = g (e x).1 ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ g (e y).1 < (e y).2

namespace Arc

/-- A relative error of at most one half preserves the sign. -/
private lemma sign_iff {a b : ℝ} (h : |a - b| ≤ (1/2 : ℝ) * |b|) :
    a < 0 ↔ b < 0 := by
  constructor
  · intro ha
    by_contra! hb
    rw [abs_of_nonneg hb, abs_of_neg (sub_neg.mpr (ha.trans_le hb))] at h
    linarith
  · intro hb
    rw [abs_of_neg hb] at h
    linarith [le_abs_self (a - b)]

private lemma normal_order {ρ : Plane → ℝ} {z : Plane} (hρ : ContDiff ℝ ∞ ρ)
    (A : Plane ≃L[ℝ] Plane) (hA : ∀ x, (A x).1 = fderiv ℝ ρ z x)
    {b : Plane → Plane} (hb : Tendsto b (𝓝 z) (𝓝 z))
    (hz : ∀ᶠ x in 𝓝 z, ρ (b x) = 0 ∧ (A (b x)).2 = (A x).2) :
    ∀ᶠ x in 𝓝 z, ρ x < 0 ↔ (A x).1 < (A (b x)).1 := by
  have hd : HasStrictFDerivAt (fun y => ρ (A.symm y))
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (A z) := by
    have h : HasStrictFDerivAt ρ (fderiv ℝ ρ z) (A.symm (A z)) := by
      rw [A.symm_apply_apply]
      exact hρ.hasStrictFDerivAt (by simp)
    have he : (fderiv ℝ ρ z).comp (A.symm : Plane →L[ℝ] Plane) =
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro y
      change fderiv ℝ ρ z (A.symm y) = y.1
      rw [← hA, A.apply_symm_apply]
    rw [← he]
    exact h.comp _ A.symm.hasStrictFDerivAt
  have ht := A.continuous.continuousAt.tendsto (x := z)
  have hpair := ht.prodMk_nhds (ht.comp hb)
  filter_upwards [hpair.eventually (hd.isLittleO.def (by norm_num : (0 : ℝ) < 1/2)), hz]
    with x hx hbx
  change ‖ρ (A.symm (A x)) - ρ (A.symm (A (b x))) - (A x - A (b x)).1‖ ≤
    1 / 2 * ‖A x - A (b x)‖ at hx
  rw [A.symm_apply_apply, A.symm_apply_apply, hbx.1, sub_zero, Prod.norm_def,
    Prod.snd_sub, hbx.2, sub_self, norm_zero, max_eq_left (norm_nonneg _),
    Prod.fst_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  exact (sign_iff hx).trans sub_neg

/-- A height function in real tangential coordinates. -/
theorem linear_graph {Ω : Set Plane} {z : Plane} {ρ : Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hzero : ρ z = 0) (hn : gradient ρ z ≠ 0)
    (hsign : ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    ∃ (A : Plane ≃L[ℝ] Plane) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f (A z).2 ∧
      -(A z).1 = f (A z).2 ∧ ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ f (A x).2 < -(A x).1 := by
  let p := projection (gradient ρ z)
  let F : Plane → Plane := fun x => (ρ x, p x)
  have hs : ContDiff ℝ ∞ F := hρ.prodMk p.contDiff
  have hd : (fderiv ℝ F z).det ≠ 0 := coordinate_invertible hρ hn
  let A := (fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero hd
  have hA (x : Plane) : A x = (fderiv ℝ ρ z x, p x) := by
    have he : (A : Plane →L[ℝ] Plane) = fderiv ℝ F z :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    have he' : HasFDerivAt F ((fderiv ℝ ρ z).prod p) z :=
      (hρ.differentiable (by simp) z).hasFDerivAt.prodMk p.hasFDerivAt
    change (A : Plane →L[ℝ] Plane) x = _
    rw [he, he'.fderiv]
    rfl
  have hp (x : Plane) : (A x).2 = p x := congrArg Prod.snd (hA x)
  obtain ⟨g,hg,hgi⟩ := inverse_near hs hd
  let P : ℝ → Plane := fun t => (0,t)
  let γ := g ∘ P
  have hP : ContDiff ℝ ∞ P := contDiff_const.prodMk contDiff_id
  have hPz : P (A z).2 = F z := Prod.ext hzero.symm (hp z)
  have hγz : γ (A z).2 = z := by rw [show γ = g ∘ P from rfl, Function.comp_apply, hPz,hg]
  have hγ : ContDiffAt ℝ ∞ γ (A z).2 := by
    have hg' := hgi.self_of_nhds.2
    rw [← hPz] at hg'
    exact hg'.comp _ hP.contDiffAt
  let b (x : Plane) := γ (A x).2
  have ht : Tendsto (fun x => (A x).2) (𝓝 z) (𝓝 (A z).2) :=
    A.continuous.snd.continuousAt.tendsto
  have hb : Tendsto b (𝓝 z) (𝓝 z) := by
    have h := hγ.continuousAt.tendsto.comp ht
    rw [hγz] at h
    exact h
  have htp : Tendsto (fun x => P (A x).2) (𝓝 z) (𝓝 (F z)) := by
    rw [← hPz]
    exact hP.continuous.continuousAt.tendsto.comp ht
  have he : ∀ᶠ x in 𝓝 z, ρ (b x) = 0 ∧ (A (b x)).2 = (A x).2 := by
    filter_upwards [htp.eventually hgi] with x hx
    exact ⟨congrArg Prod.fst hx.1, (hp _).trans (congrArg Prod.snd hx.1)⟩
  have ho := normal_order hρ A (fun x => congrArg Prod.fst (hA x)) hb he
  refine ⟨A,fun t => -(A (γ t)).1, (A.contDiff.contDiffAt.comp _ hγ).fst.neg, ?_, ?_⟩
  · simp only [hγz]
  · filter_upwards [ho,hsign] with x hx hs'
    exact hs'.trans (hx.trans neg_lt_neg_iff.symm)

end Arc

/-- Every boundary point has linear coordinates and a smooth height
function defining the domain locally as a strict epigraph. -/
theorem graphBoundary_of_smooth {Ω : Set Plane}
    (hs : ∀ z ∈ frontier Ω, ∃ ρ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧
      ρ z = 0 ∧ gradient ρ z ≠ 0 ∧ ∀ᶠ x in 𝓝 z, x ∈ Ω ↔ ρ x < 0) :
    GraphBoundary (vector '' Ω) := by
  intro x hx
  change x ∈ frontier (vectorEquiv.toHomeomorph '' Ω) at hx
  rw [← vectorEquiv.toHomeomorph.image_frontier] at hx
  obtain ⟨z,hz,hx⟩ := hx
  change vectorEquiv z = x at hx
  subst x
  obtain ⟨ρ,hρ,hz',hn,hside⟩ := hs z hz
  obtain ⟨A,f,hf,he,hg⟩ := Arc.linear_graph hρ hz' hn hside
  let r : TangentLine ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let e : Vec ≃L[ℝ] (TangentLine × ℝ) :=
    ((vectorEquiv.symm.trans A).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans
      (r.symm.prodCongr (ContinuousLinearEquiv.neg ℝ))
  let g := f ∘ r
  have h₁ (v : Vec) : r (e v).1 = (A (vectorEquiv.symm v)).2 :=
    r.apply_symm_apply _
  have h₂ (v : Vec) : (e v).2 = -(A (vectorEquiv.symm v)).1 := rfl
  have hc : ContDiffAt ℝ ∞ g (e (vectorEquiv z)).1 := by
    have hd : ContDiffAt ℝ ∞ f (r (e (vectorEquiv z)).1) := by
      rw [h₁,vectorEquiv.symm_apply_apply]
      exact hf
    exact hd.comp _ r.contDiff.contDiffAt
  obtain ⟨s,hs,hgs⟩ := hc.contDiffOn (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ by simp)
    (by simp)
  obtain ⟨t,hts,ht,hxt⟩ := mem_nhds_iff.mp hs
  refine ⟨e,g,t,ht,hxt,hgs.mono hts,?_,?_⟩
  · rw [h₂, show g = f ∘ r from rfl, Function.comp_apply, h₁, vectorEquiv.symm_apply_apply]
    exact he
  · have ht : Tendsto vectorEquiv.symm (𝓝 (vectorEquiv z)) (𝓝 z) := by
      simpa only [vectorEquiv.symm_apply_apply] using
        (vectorEquiv.symm.continuous.tendsto (vectorEquiv z))
    filter_upwards [ht.eventually hg] with v hv
    rw [h₂, show g = f ∘ r from rfl, Function.comp_apply, h₁, ← hv]
    constructor
    · rintro ⟨y,hy,rfl⟩
      change vectorEquiv.symm (vectorEquiv y) ∈ Ω
      rwa [vectorEquiv.symm_apply_apply]
    · exact fun hm => ⟨_,hm,vectorEquiv.apply_symm_apply _⟩

theorem Domain.graphBoundary {Ω Γ : Set Plane} (h : Domain Ω Γ) :
    GraphBoundary (vector '' Ω) :=
  graphBoundary_of_smooth h.smooth

end LocalizedBoundary
