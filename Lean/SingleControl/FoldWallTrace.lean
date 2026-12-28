module
public import SingleControl.FoldArcs
public import SingleControl.MirrorWall
import Planar.WallData.Normal
import Planar.Travel.Arclength
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifying the signed normal stream with wall flux -/
@[expose] public noncomputable section
namespace SingleControl.Fold
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial Planar.ArcControl
open SingleControl.Separate SingleControl.Tied SingleControl.Reflection
open Planar.InletProof (flux flux_in flux_out)
open scoped ContDiff Topology InnerProductSpace

variable {Ω Γ D : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}
  {ι : Type} [Fintype ι] {F : Family dom p ι} {x : Plane}

private theorem gate_center {d : Chart Ω (frontier Ω)} (a : c.Aligned d)
    {t : ℝ} (ht : t ∈ Ioo 0 5) (ho : t ∉ Ioo 1 2) (ho' : t ∉ Ioo 3 4) :
    d.ξ t ∉ c.ξ '' Planar.ArcControl.region c := by
  rintro ⟨s,hs,h⟩
  rcases hs with hs|hs
  · obtain ⟨y,hy,rfl⟩ := Planar.Travel.inlet_label hs
    rw [← a.inlet y (Ioo_subset_Icc_self hy)] at h
    have hy' : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact ho ((d.inj hy' ht h) ▸ hy)
  · obtain ⟨y,hy,rfl⟩ := Planar.Travel.outlet_label hs
    rw [← a.outlet y (Ioo_subset_Icc_self hy)] at h
    have hy' : y ∈ Ioo (0:ℝ) 5 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact ho' ((d.inj hy' ht h) ▸ hy)

private theorem chart_flux (p : Densities c) {d : Chart Ω (frontier Ω)}
    (a : c.Aligned d) {t : ℝ} (ht : t ∈ Ioo 0 5) :
    ((-@GatePair.P₁ p.gates) t).1 / d.rate t = -onWall c (flux p) (d.ξ t) := by
  change -(@GatePair.g p.gates t - @GatePair.f p.gates t) / d.rate t = _
  by_cases hi : t ∈ Ioo (1:ℝ) 2
  · have hg := @GatePair.g_off p.gates t (fun h => by linarith [h.1,hi.2])
    rw [hg,zero_sub,neg_neg,(Planar.Travel.align_in a hi).1,a.inlet _ (Ioo_subset_Icc_self hi),
      onWall_value _ (Or.inl (c.inlet_iff.mpr hi)),flux_in p (c.inlet_iff.mpr hi),neg_neg]
    exact mul_div_cancel_left₀ _ c.pos.ne'
  have hf := @GatePair.f_off p.gates t hi
  by_cases ho : t ∈ Ioo (3:ℝ) 4
  · rw [hf,sub_zero,neg_div,(Planar.Travel.align_out a ho).1,a.outlet _ (Ioo_subset_Icc_self ho),
      onWall_value _ (Or.inr (c.outlet_iff.mpr ho)),flux_out p (c.outlet_iff.mpr ho)]
    exact congrArg Neg.neg (mul_div_cancel_left₀ _ (sub_pos.mpr c.length_pos).ne')
  rw [hf,@GatePair.g_off p.gates t ho,sub_self,neg_zero,zero_div,
    onWall_off _ (gate_center a ht hi ho),neg_zero]

theorem wall_flux_eq (dom : Domain Ω Γ) (p : Densities c) (hx : x ∈ frontier Ω) :
    ⟪WallDepth.wallNormal dom x,Jgrad (normalStream dom p).ψ x⟫_ℝ =
      -onWall c (flux p) x := by
  obtain ⟨d,a,h⟩ := normal_spec dom p
  by_cases hi : x ∈ d.ξ '' Ioo 0 5
  · obtain ⟨t,ht,rfl⟩ := hi
    obtain ⟨ρ,hρ,h₀,hn,hs,hN⟩ := d.normal _ ht
    rw [WallDepth.wallNormal_eq dom hx hρ h₀ hn hs,← hN,Jgrad_eq,← chart_flux p a ht,← h.flux _ ht]
    simp [PiLp.inner_apply,Fin.sum_univ_two,vector,Transit.dot,mul_comm]
  have ho : x ∉ c.ξ '' Planar.ArcControl.region c := by
    rintro ⟨s,hs,rfl⟩
    rcases hs with hs|hs
    · obtain ⟨t,ht,rfl⟩ := Planar.Travel.inlet_label hs
      exact hi ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,a.inlet _ (Ioo_subset_Icc_self ht)⟩
    · obtain ⟨t,ht,rfl⟩ := Planar.Travel.outlet_label hs
      exact hi ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,a.outlet _ (Ioo_subset_Icc_self ht)⟩
  obtain ⟨ρ,hρ,h₀,hn,hs⟩ := dom.smooth x hx
  rw [WallDepth.wallNormal_eq dom hx hρ h₀ hn hs,real_inner_smul_left,Jgrad_eq,
    real_inner_comm,Planar.WallData.gradient_pair,h.outer _ hx hi _ hρ hn hs,
    mul_zero,onWall_off _ ho,neg_zero]

end SingleControl.Fold
