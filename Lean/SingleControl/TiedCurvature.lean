module
public import SingleControl.TiedArc

/-! # The curvature test with signed copies supported on separated intervals -/

@[expose] public noncomputable section
namespace SingleControl.Tied
open Set Filter LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Rigidity SingleControl.Separate
open scoped ContDiff Topology

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {dom : Domain Ω Γ}

open SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Reversal
open SingleControl.SignedRealization (Law)
variable {I : Law p} {Z : H Ω} {ι : Type} [Fintype ι]

theorem continuous_curvature (c : Arcs Ω Γ) : Continuous (curvature (inlet c)) := by
  have hs (k : Fin 2) : ContDiff ℝ ∞ (fun t => c.n t k) := by
    let L : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) k
    exact L.contDiff.comp c.regular
  exact ((hs 0).continuous.mul ((hs 1).continuous_deriv (by simp))).sub
    ((hs 1).continuous.mul ((hs 0).continuous_deriv (by simp)))

namespace Pattern
variable {A : Pattern dom I ι} {l r : ℝ}

theorem Prepared.bump (h : A.Prepared Z) (hlr : l < r) (hi : Ioo l r ⊆ Ioo A.a A.b) :
    ∃ s ∈ Ioo l r, ∃ (v : Switched.Stream) (η : ℝ → ℝ), A.Test Z η v ∧
      deriv (v.ψ ∘ c.ξ) s = 0 ∧ wallD c v.ψ s ≠ 0 := by
  obtain ⟨m,hm,hm'⟩ := exists_between hlr
  obtain ⟨x,hx,hx'⟩ := exists_between hm
  obtain ⟨q,hq,_⟩ := Level.prescribe (isOpen_Ioo.mem_nhds (show x ∈ Ioo l m from ⟨hx,hx'⟩)) 0
  have hlo : Ioo l m ⊆ Ioo l r := Ioo_subset_Ioo le_rfl hm'.le
  have hhi : Ioo m r ⊆ Ioo l r := Ioo_subset_Ioo hm.le le_rfl
  obtain ⟨v,hv⟩ := h _ q.smooth q.compact (q.localizes.trans (hlo.trans hi))
  have hz (s) (hs : s ∈ Ioo m r) : v.ψ (c.ξ s) = 0 :=
    (hv.1.first_value _ (hi (hhi hs))).trans (q.vanish fun h => (not_lt.mpr hs.1.le) h.2)
  have hh := hi (hlo (show x ∈ Ioo l m from ⟨hx,hx'⟩))
  have hn : v.ψ (c.ξ x) ≠ 0 := by rw [hv.1.first_value x hh,hq]; exact one_ne_zero
  obtain ⟨s,hs,hd⟩ := detects dom hm' (hhi.trans (hi.trans A.first)) hv.harmonic hz (A.first hh) hn
  have he : (v.ψ ∘ c.ξ) =ᶠ[𝓝 s] fun _ => 0 := (isOpen_Ioo.eventually_mem hs).mono hz
  exact ⟨s,hhi hs,v,_,hv,he.deriv_eq.trans (deriv_const _ _),hd⟩

/-- Every subinterval contains a point where the bracket detects curvature. -/
theorem Prepared.dense (h : A.Prepared Z) (hz : ProfileLift p Z) (j : ι)
    (hlr : l < r) (hi : Ioo l r ⊆ Ioo A.a A.b) :
    ∃ s ∈ Ioo l r, curvature (inlet c) (A.e j*s+A.d j) = curvature (inlet c) s := by
  obtain ⟨s,hs,v,η,hv,h₀,hn⟩ := h.bump hlr hi
  obtain ⟨q,_,hq⟩ := Level.prescribe (isOpen_Ioo.mem_nhds (hi hs)) 1
  obtain ⟨u,hu⟩ := h _ q.smooth q.compact q.localizes
  have he : (u.ψ ∘ c.ξ) =ᶠ[𝓝 s] q.q := (isOpen_Ioo.eventually_mem (hi hs)).mono hu.1.first_value
  exact ⟨s,hs,curvature_at dom (A.orient j) (hi hs) (A.first (hi hs))
    (A.inside j s (hi hs)) hu.harmonic hv.harmonic (hu.1.signed j) (hv.1.signed j)
    (hu.inward hz j) (hv.inward hz j) (he.deriv_eq.trans hq.deriv) h₀ hn
    (hu.bracket hv hz j s (hi hs))⟩

theorem Prepared.curv (h : A.Prepared Z) (hz : ProfileLift p Z) (j : ι)
    (s : ℝ) (hs : s ∈ Ioo A.a A.b) :
    curvature (inlet c) (A.e j*s+A.d j) = curvature (inlet c) s := by
  by_contra hn
  have hc : Continuous (fun t => curvature (inlet c) (A.e j*t+A.d j)) :=
    (continuous_curvature c).comp ((continuous_const.mul continuous_id').add continuous_const)
  obtain ⟨l,r,hl,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hs) ((isOpen_ne_fun hc (continuous_curvature c)).mem_nhds hn))
  obtain ⟨t,ht,he⟩ := h.dense hz j (hl.1.trans hl.2) (hi.trans inter_subset_left)
  exact (hi ht).2 he

def Prepared.family (h : A.Prepared Z) (hz : ProfileLift p Z) : Family dom p ι where
  base := A.base
  a := A.a
  b := A.b
  lt := A.lt
  e := A.e
  d := A.d
  orient := A.orient
  e_base := A.e_base
  d_base := A.d_base
  inside := A.inside
  apart := A.apart
  f := A.f
  Y := A.Y
  curv := h.curv hz
  lift η hη hc hp := by
    obtain ⟨u,hu⟩ := h η hη hc hp
    exact ⟨u,hu.harmonic,hu.1.1,hu.1.2,hu.inward hz⟩

end Pattern
end SingleControl.Tied
