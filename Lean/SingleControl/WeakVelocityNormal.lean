module
public import Planar.WallData.Endpoint

/-! # Exactly when the reconstructed velocity belongs to the tangent energy space -/
@[expose] public noncomputable section
namespace SingleControl.WeakVelocity
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.WallData
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane} {dom : Domain Ω Γ} {q : Plane → ℝ} {u : H1 Ω}

theorem normal_zero (a : IsPotential dom q u) (ht : u.val 0 ∈ Solenoidal Ω) :
    ∀ x ∈ frontier Ω, q x = 0 := by
  let y : X Ω := ⟨u.val,u.property,ht⟩
  have hc : curl Ω y = 0 := a.irrotational
  have hy : y = 0 := dom.curl_bijective.1 (hc.trans (map_zero _).symm)
  have hz : u.val 0 = 0 := (congrArg (val Ω) hy).trans (map_zero _)
  obtain ⟨p,hp,_,_,_,hn,he⟩ := a.primitive
  have ha : gradient p =ᵐ[volume.restrict Ω] fun _ => 0 := by
    rw [hz] at he
    exact he.symm.trans (Lp.coeFn_zero _ _ _)
  have hg : Continuous (gradient p) := gradMap.continuous.comp (hp.continuous_fderiv one_ne_zero)
  have hh := Measure.eqOn_open_of_ae_eq ha dom.isOpen hg.continuousOn continuousOn_const
  intro x hx
  have h₀ : gradient p x = 0 := hh.closure hg continuous_const hx.1
  rw [← hn _ hx,h₀,inner_zero_right]

theorem tangent_iff (h : Prescribed dom q u) :
    u.val 0 ∈ Solenoidal Ω ↔ ∀ x ∈ frontier Ω, q x = 0 := by
  constructor
  · intro ht
    obtain ⟨ψ,hψ,he,hv⟩ := h
    have ha := isPotential dom hψ he
    have hk := Prescribed.difference (u := u) ⟨ψ,hψ,he,hv⟩ ha.prescribed
    exact normal_zero ha (by simpa using (Solenoidal Ω).sub_mem ht hk)
  intro hq
  simpa using h.difference (prescribed_zero dom hq)

theorem solution_tangent {ν T : ℝ} {F W : ℝ → H Ω} {N φ : ℝ → Plane → ℝ}
    {z₀ : Scalar Ω} {z : ℝ → Scalar Ω} {v : ℝ → H1 Ω}
    (a : Solution dom ν T F N φ z₀ z W v) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (v t).val 0 ∈ Solenoidal Ω ↔ ∀ x ∈ frontier Ω, N t x = 0 :=
  tangent_iff (a.normal t ht)

end SingleControl.WeakVelocity

