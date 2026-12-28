module

public import Planar.InteriorProof.PropPaths

/-!
# Transport of compact tests

For the positive-time pullback, the test curve at time r is the
pullback through t-r. Its derivative cancels the local transport part
of the generator. The support moves by the inverse area-preserving flow.
-/
@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
variable {Ω D : Set Plane} {ψ : Plane → ℝ}

structure Pull (Ω : Set Plane) (ψ : Plane → ℝ) where
  g : Extension.Flow (closure Ω) ψ
  maps : ∀ t, MapsTo (g.Φ t) Ω Ω
  measure : ∀ t, MeasurePreserving (g.Φ t) (volume.restrict Ω) (volume.restrict Ω)
  P : ℝ → Scalar Ω →L[ℝ] Scalar Ω
  zero : ∀ f, P 0 f = f
  add : ∀ t s f, P (t+s) f = P t (P s f)
  iso : ∀ t f, ‖P t f‖ = ‖f‖
  joint : Continuous (fun z : ℝ × Scalar Ω => P z.1 z.2)
  formula : ∀ t f, ⇑(P t f) =ᵐ[volume.restrict Ω] (⇑f ∘ g.Φ t)
  generator : ∀ f ∈ patchTests Ω Ω, ∀ v, Represents f v →
    ∃ a : Scalar Ω, HasDerivAt (fun t => P t f) a 0 ∧ ⇑a =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ v x (Extension.field ψ x)

namespace Pull
variable (p : Pull Ω ψ)

def A (f : Scalar Ω) := deriv (fun t => p.P t f) 0

theorem deriv_zero (f : Scalar Ω) (hf : f ∈ patchTests Ω Ω) :
    HasDerivAt (fun t => p.P t f) (p.A f) 0 := by
  obtain ⟨v,hv,_⟩ := hf
  have hz : f ∈ patchTests Ω Ω := ⟨v,hv,hv.2.2.1⟩
  obtain ⟨a,ha,_⟩ := p.generator f hz v hv
  rw [A,ha.deriv]
  exact ha

theorem action (f : Scalar Ω) (hf : f ∈ patchTests Ω Ω) (v : Plane → ℝ)
    (hv : Represents f v) : ⇑(p.A f) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ v x (Extension.field ψ x) := by
  obtain ⟨a,ha,h⟩ := p.generator f hf v hv
  rwa [A,ha.deriv]

theorem local_action (hs : ContDiff ℝ ∞ ψ) (f : Scalar Ω) (hf : f ∈ patchTests Ω D) :
    p.A f ∈ patchTests Ω D := by
  obtain ⟨v,hv,hD⟩ := hf
  let b := fun x => fderiv ℝ v x (Extension.field ψ x)
  have hb : tsupport b ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra he
    exact hx (by simp [b,fderiv_of_notMem_tsupport ℝ he])
  have hs' : ContDiff ℝ ∞ b :=
    (hv.1.fderiv_right (by simp)).clm_apply (Extension.field_smooth hs)
  exact ⟨b,⟨hs',hv.2.1.of_isClosed_subset (isClosed_tsupport _) hb,
    hb.trans hv.2.2.1,(p.action f ⟨v,hv,hv.2.2.1⟩ v hv).symm⟩,hb.trans hD⟩

theorem inverse (t : ℝ) (x : Plane) : p.g.Φ (-t) (p.g.Φ t x) = x := by
  rw [← p.g.group,neg_add_cancel,p.g.identity]

theorem space_smooth (t : ℝ) : ContDiff ℝ ∞ (p.g.Φ t) :=
  p.g.joint.comp (contDiff_const.prodMk contDiff_id)

theorem test (t : ℝ) (B : Set Plane) {f : Scalar Ω}
    (hf : f ∈ patchTests Ω B) : p.P t f ∈ patchTests Ω (p.g.Φ (-t) '' B) := by
  obtain ⟨v,hv,hB⟩ := hf
  have hc := hv.2.1.isCompact.image (p.space_smooth (-t)).continuous
  have ht : tsupport (v ∘ p.g.Φ t) ⊆ p.g.Φ (-t) '' tsupport v := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    exact ⟨p.g.Φ t x,subset_tsupport v hx,p.inverse t x⟩
  exact ⟨_,⟨hv.1.comp (p.space_smooth t),hc.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans (image_subset_iff.mpr (fun _ h => p.maps _ (hv.2.2.1 h))),
    ((p.measure t).quasiMeasurePreserving.ae_eq_comp hv.2.2.2).trans (p.formula t f).symm⟩,
    ht.trans (image_mono hB)⟩

theorem carries (e : VorticityEvolution Ω D) (he : e.transport = p.A)
    (t : ℝ) (B : Set Plane) (hB : B ⊆ Ω) : e.Carries t B (p.g.Φ t '' B) := by
  intro z hz
  have h₁ : z ∈ patchTests Ω Ω := patchTests_mono
    (image_subset_iff.mpr fun _ h => p.maps _ (hB h)) hz
  let f := fun r => p.P (t-r) z
  have h₂ (r) : f r ∈ patchTests Ω Ω := patchTests_mono
    (image_subset_iff.mpr fun _ h => p.maps _ h) (p.test (t-r) Ω h₁)
  refine ⟨f,by simp [f,p.zero],?_,h₂,?_⟩
  · simp only [f,sub_zero]
    refine patchTests_mono ?_ (p.test t _ hz)
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [p.inverse]
  intro r
  have hd := (p.deriv_zero (f r) (h₂ r))
  have h : HasDerivAt (fun s => r - s) (-1) r := by
    simpa using (hasDerivAt_id' r).const_sub r
  rw [← sub_self r] at hd
  have hh := hd.scomp r h
  have eq (s : ℝ) : p.P (r-s) (f r) = f s := by
    simp only [f,← p.add,show r-s+(t-r) = t-s by ring]
  rw [he]
  simpa only [Function.comp_def,eq,neg_smul,one_smul] using hh

end Pull
end Planar.Interior.Transport
