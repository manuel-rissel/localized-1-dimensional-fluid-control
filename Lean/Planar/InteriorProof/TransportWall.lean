module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.Fields
public import Boundary.SwitchedStreams
public import Boundary.Torsion

/-!
# Invariance of the fluid domain under the steady flow

At a nonzero stream level the orbit cannot reach the boundary. A point
mapped outside the closure would therefore have a whole neighbourhood
where the stream vanishes, making that point stationary. Openness of
the time maps and the nonzero torsion gradient on the boundary exclude
contact with the wall itself.
-/

@[expose] public noncomputable section
namespace Planar.Interior.Transport
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

variable {Ω Γ : Set Plane} {ψ : Plane → ℝ}

private theorem fixed (g : Extension.Flow (closure Ω) ψ) {x : Plane}
    (hz : g.Z x = 0) (t : ℝ) : g.Φ t x = x := by
  have h (s : ℝ) : HasDerivAt (fun r => g.Φ r x) 0 s := by
    have hd := (((Switched.generator g le_rfl).spatial s (g.Φ 0 x)).hasFDerivAt
      |>.comp_hasDerivAt 0 (g.curve x 0))
    change HasDerivAt (fun r => g.Φ s (g.Φ r x))
      (fderiv ℝ (g.Φ s) (g.Φ 0 x) (g.Z (g.Φ 0 x))) 0 at hd
    simp only [g.identity,hz,map_zero,← g.group] at hd
    have hz' : g.Z (g.Φ s x) = 0 := by
      have he' : HasDerivAt (fun r => g.Φ (s+r) x) (g.Z (g.Φ s x)) 0 := by
        simpa [Function.comp_def] using (g.curve x (s+0)).scomp (0:ℝ) ((hasDerivAt_id' 0).const_add s)
      exact he'.unique hd
    exact hz' ▸ g.curve x s
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0).trans (g.identity x)

private theorem nonzero_level (dom : Domain Ω Γ) (g : Extension.Flow (closure Ω) ψ)
    (hs : ContDiff ℝ ∞ ψ) (hwall : ∀ x ∈ frontier Ω, ψ x = 0)
    {x : Plane} (hx : x ∈ Ω) (hne : ψ x ≠ 0) (t : ℝ) : g.Φ t x ∈ Ω := by
  let γ (s : ℝ) := g.Φ s x
  let f := ψ ∘ γ
  let U := γ ⁻¹' Ω
  let A := U ∩ f ⁻¹' {ψ x}
  have hg : Differentiable ℝ γ := fun s => (g.curve x s).differentiableAt
  have hf : Differentiable ℝ f := (hs.differentiable (by simp)).comp hg
  have hu : IsOpen U := dom.isOpen.preimage hg.continuous
  have hd : EqOn (deriv f) 0 U := by
    intro s hs'
    have hd := (hs.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s
      (g.curve x s)
    refine hd.deriv.trans ?_
    rw [g.agree _ (subset_closure hs'), FlowAnalysis.PhysicalStress.clm_apply_coordinates]
    simp [Extension.field,γ,mul_comm]
  have hop : IsOpen A := hu.isOpen_inter_preimage_of_deriv_eq_zero hf.differentiableOn
    hd {ψ x}
  have hcl : IsClosed A := by
    have he : A = γ ⁻¹' closure Ω ∩ f ⁻¹' {ψ x} := by
      ext s
      constructor
      · exact fun h => ⟨subset_closure h.1,h.2⟩
      rintro ⟨h,hf'⟩
      refine ⟨?_,hf'⟩
      by_contra hh
      exact hne ((show ψ (γ s) = ψ x from hf').symm.trans (hwall _ ⟨h,
        fun hi => hh (show γ s ∈ Ω from interior_subset hi)⟩))
    rw [he]
    exact (isClosed_closure.preimage hg.continuous).inter
      (isClosed_singleton.preimage hf.continuous)
  have ha : IsClopen A := ⟨hcl,hop⟩
  have h0 : (0:ℝ) ∈ A := by simp [A,U,f,γ,g.identity,hx]
  have ht : t ∈ A := by rw [ha.eq_univ ⟨0,h0⟩]; trivial
  exact ht.1

private theorem image_closure (dom : Domain Ω Γ) (g : Extension.Flow (closure Ω) ψ)
    (hs : ContDiff ℝ ∞ ψ) (hwall : ∀ x ∈ frontier Ω, ψ x = 0) (t : ℝ) :
    MapsTo (g.Φ t) Ω (closure Ω) := by
  intro x hx
  by_contra hn
  have hc : Continuous (g.Φ t) := (Switched.generator g le_rfl).spatial t |>.continuous
  have hz : ψ =ᶠ[𝓝 x] 0 := by
    filter_upwards [dom.isOpen.mem_nhds hx,
      hc.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hn)] with y hy he
    exact Classical.byContradiction fun h => he (subset_closure (nonzero_level dom g hs hwall hy h t))
  have hZ : g.Z x = 0 := by
    rw [g.agree _ (subset_closure hx)]
    simp [Extension.field,hz.fderiv_eq]
  exact hn ((fixed g hZ t).symm ▸ subset_closure hx)

private theorem interior_closure_subset (dom : Domain Ω Γ) : interior (closure Ω) ⊆ Ω := by
  intro x hx
  by_contra hn
  have hw : x ∈ frontier Ω := ⟨interior_subset hx,fun he => hn (interior_subset he)⟩
  obtain ⟨u,_,hzero,_,hp,hg⟩ := dom.torsion
  have hmin : IsLocalMin u x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    rw [hzero x hw]
    by_cases h : y ∈ Ω
    · exact (hp y h).le
    exact (hzero y ⟨hy,fun he => h (interior_subset he)⟩).ge
  exact hg x hw (by simp [Spatial.gradient,hmin.fderiv_eq_zero])

theorem preserves (dom : Domain Ω Γ) (g : Extension.Flow (closure Ω) ψ)
    (hs : ContDiff ℝ ∞ ψ) (hwall : ∀ x ∈ frontier Ω, ψ x = 0) (t : ℝ) :
    MapsTo (g.Φ t) Ω Ω := by
  intro x hx
  apply interior_closure_subset dom
  rw [mem_interior_iff_mem_nhds]
  have hc : Continuous (g.Φ (-t)) := (Switched.generator g le_rfl).spatial (-t) |>.continuous
  have he : g.Φ (-t) (g.Φ t x) ∈ Ω := by rw [← g.group,neg_add_cancel,g.identity]; exact hx
  filter_upwards [hc.continuousAt.eventually (dom.isOpen.mem_nhds he)] with y hy
  have hm := image_closure dom g hs hwall t hy
  rwa [← g.group,add_neg_cancel,g.identity] at hm

theorem volume_preserving (dom : Domain Ω Γ) (g : Extension.Flow (closure Ω) ψ)
    (hs : ContDiff ℝ ∞ ψ) (hwall : ∀ x ∈ frontier Ω, ψ x = 0) (t : ℝ) :
    MeasurePreserving (g.Φ t) (volume.restrict Ω) (volume.restrict Ω) := by
  have hp : MeasurePreserving (g.Φ t) := (Switched.generator g le_rfl).area t
  have he : g.Φ t ⁻¹' Ω = Ω := by
    apply Subset.antisymm _ (preserves dom g hs hwall t)
    intro x hx
    have h := preserves dom g hs hwall (-t) (show g.Φ t x ∈ Ω from hx)
    rwa [← g.group,neg_add_cancel,g.identity] at h
  refine ⟨hp.measurable,?_⟩
  have hr := Measure.restrict_map (μ := volume) hp.measurable dom.isOpen.measurableSet
  rwa [hp.map_eq,he,eq_comm] at hr

end Planar.Interior.Transport
