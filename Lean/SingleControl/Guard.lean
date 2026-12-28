module
public import SingleControl.OneSided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform clearance of a compact tube, including the two half-cycle excursions -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket SingleControl.Chart
open scoped Topology ContDiff
variable {K K' Ω Γ A E U C : Set Plane} {u v f : Plane → ℝ}
    (Y : Extension.Flow K u) (Z : Extension.Flow K' v)
    {σ R T t r d L θ : ℝ}


def orbit (p : ℝ × ℝ × Plane) := Y.Φ p.1 (Z.Φ p.2.1 p.2.2)

def Guard (Ω I C H : Set Plane) (T R r d : ℝ) : Prop :=
  Ω ⊆ closedBall (0:Plane) R ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ thickening r C,
    ∀ b ∈ Icc (0:ℝ) r,
      Y.Φ b (Z.Φ t x) ∈ closedBall (0:Plane) R ∧
      2*d ≤ infDist (Y.Φ b (Z.Φ t x)) I ∧
      (x ∈ H → ∀ y ∈ frontier Ω, d ≤ dist y (Y.Φ b (Z.Φ t x)))

variable {H : Set Plane}

theorem enlarge_orbit (dom : Domain Ω Γ) (hz : Z.Z ∈ sources Ω E)
    (he : IsClosed E) (hc : IsCompact C) (hh : IsClosed H) (hi : H ⊆ Ω)
    (hp : ∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ C, Z.Φ t x ∉ E) :
    ∃ r > 0, ∃ B : Set (ℝ × ℝ × Plane), IsCompact B ∧
      (∀ t ∈ Icc (0:ℝ) T, ∀ x ∈ thickening r C, ∀ b ∈ Icc (0:ℝ) r, (b,t,x) ∈ B) ∧
      ∀ p ∈ B, orbit Y Z p ∉ E ∧ (p.2.2 ∈ H → orbit Y Z p ∈ Ω) := by
  let J := ({0} : Set ℝ) ×ˢ Icc (0:ℝ) T ×ˢ C
  have hj : IsCompact J := isCompact_singleton.prod (isCompact_Icc.prod hc)
  have hm : Continuous (orbit Y Z) := Y.joint.continuous.comp
    (continuous_fst.prodMk (Z.joint.continuous.comp continuous_snd))
  let D := orbit Y Z ⁻¹' Eᶜ ∩ ((fun p : ℝ × ℝ × Plane => p.2.2) ⁻¹' Hᶜ ∪ orbit Y Z ⁻¹' Ω)
  have ho : IsOpen D := (he.isOpen_compl.preimage hm).inter
    ((hh.isOpen_compl.preimage continuous_snd.snd).union (dom.isOpen.preimage hm))
  have hs : J ⊆ D := by
    rintro ⟨b,t,x⟩ ⟨hb,ht,hx⟩
    change b = 0 at hb
    subst b
    simp only [D,mem_inter_iff,mem_preimage,mem_union,mem_compl_iff,orbit,Y.identity]
    refine ⟨hp _ ht _ hx,or_iff_not_imp_left.mpr ?_⟩
    intro hx'
    exact one_sided Z dom hz he.isOpen_compl (disjoint_compl_left.mono_right inter_subset_right)
      (hi (not_not.mp hx')) ht.1 (fun s h => hp s ⟨h.1,h.2.trans ht.2⟩ _ hx)
  obtain ⟨s,hs',hb⟩ := hj.exists_cthickening_subset_open ho hs
  refine ⟨s/2,half_pos hs',cthickening s J,hj.cthickening,?_,?_⟩
  · intro t ht x hx b hb'
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    apply thickening_subset_cthickening
    refine mem_thickening_iff.mpr ⟨(0,t,y),⟨rfl,ht,hy⟩,?_⟩
    rw [Prod.dist_eq]
    change max (dist b 0) (dist (t,x) (t,y)) < s
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hb'.1,max_lt_iff,max_lt_iff,dist_self]
    exact ⟨hb'.2.trans_lt (half_lt_self hs'),hs',hxy.trans (half_lt_self hs')⟩
  · intro p hp
    obtain ⟨he',h⟩ := hb hp
    exact ⟨he',fun hx => h.resolve_left (fun hn => hn hx)⟩

end SingleControl.Reversal
