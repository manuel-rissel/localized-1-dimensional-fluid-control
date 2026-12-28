module

public import Planar.InletProof.LineDensity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Good inlet labels meet a dense subset of a transverse line through each point -/

@[expose] public noncomputable section
namespace Planar.InletProof
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {A : Set Plane} {B I : Set ℝ} {F : Plane → ℝ}

theorem open_locus {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V : Set Y} {f : X → Y} (ho : IsOpen U) (hf : ContinuousOn f U)
    (hv : IsOpen V) : IsOpen (U ∩ f ⁻¹' V) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hm := ho.mem_nhds hx.1
  exact inter_mem hm ((hf.continuousAt hm) (hv.mem_nhds hx.2))

theorem good_on_line (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ F Ω)
    (hd : ∀ x ∈ Ω, F x ∈ closure B) {p : ℝ → Plane} {v : Plane} {t : ℝ}
    (hp : ContDiff ℝ ∞ p) (hp' : HasDerivAt p v t)
    (ht : p t ∈ Ω) (hn : fderiv ℝ F (p t) v ≠ 0) :
    t ∈ closure {s | p s ∈ Ω ∩ F ⁻¹' B} := by
  have hf₀ := hf.contDiffAt (ho.mem_nhds ht)
  have h' := (hf₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp'
  have hm := ((hf₀.comp t hp.contDiffAt).hasStrictDerivAt' h' (by simp)).map_nhds_eq hn
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hi : (F ∘ p) '' (V ∩ p ⁻¹' Ω) ∈ 𝓝 (F (p t)) := by
    rw [← Function.comp_apply (f := F) (g := p),← hm]
    exact image_mem_map (inter_mem hV (hp.continuous.continuousAt (ho.mem_nhds ht)))
  obtain ⟨_,⟨s,⟨h₁,h₂⟩,rfl⟩,h₃⟩ := mem_closure_iff_nhds.mp (hd _ ht) _ hi
  exact ⟨s,h₁,h₂,h₃⟩

theorem transverse_of_label (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ F Ω)
    (hd : ∀ x ∈ Ω, F x ∈ closure B)
    (hn : ∀ x ∈ Ω, ∃ v, fderiv ℝ F x v = 1) :
    Transverse Ω (Ω ∩ F ⁻¹' B) := by
  let A (v : Plane) := Ω ∩ (fun p => fderiv ℝ F p v) ⁻¹' ({0}ᶜ : Set ℝ)
  have ha (v : Plane) : IsOpen (A v) := open_locus ho
    ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const)
    isClosed_singleton.isOpen_compl
  refine ⟨A (0,1),A (1,0),ha _,ha _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨v,hv⟩ := hn p hp
    by_cases h : fderiv ℝ F p (0,1) = 0
    · refine Or.inr ⟨hp,?_⟩
      change fderiv ℝ F p (1,0) ≠ 0
      intro h'
      have he : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by
        ext <;> simp
      rw [he,map_add,map_smul,map_smul,h,h'] at hv
      simp at hv
    exact Or.inl ⟨hp,h⟩
  · intro p hp
    exact good_on_line ho hf hd (p := fun s => (p.1,s))
      (contDiff_const.prodMk contDiff_id)
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' _)) hp.1 hp.2
  · intro p hp
    exact good_on_line ho hf hd (p := fun s => (s,p.2))
      (contDiff_id.prodMk contDiff_const)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const p.1 p.2)) hp.1 hp.2

theorem inverse_label {U : Set Plane} {Z : Plane → Plane} (ho : IsOpen Ω)
    (hu : IsOpen U) (hs : ContDiffOn ℝ ∞ Z U) (hb : BijOn Z U Ω)
    (hi : ContDiffOn ℝ ∞ (Function.invFunOn Z U) Ω) (x : Plane) (hx : x ∈ Ω) :
    ∃ v, fderiv ℝ (fun z => (Function.invFunOn Z U z).2) x v = 1 := by
  let R := fun z => (Function.invFunOn Z U z).2
  obtain ⟨p,hp,rfl⟩ := hb.surjOn hx
  have hd := ((hs.contDiffAt (hu.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hr : ContDiffAt ℝ ∞ R (Z p) := (hi.contDiffAt (ho.mem_nhds hx)).snd
  have he : R ∘ Z =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [hu.mem_nhds hp] with u hu'
    exact congrArg Prod.snd (hb.injOn.leftInvOn_invFunOn hu')
  have h := ((hr.differentiableAt (by simp)).hasFDerivAt.comp p hd).congr_of_eventuallyEq he.symm
  have hh := h.unique (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  exact ⟨fderiv ℝ Z p (0,1),congrArg (fun g : Plane →L[ℝ] ℝ => g (0,1)) hh⟩

end Planar.InletProof
