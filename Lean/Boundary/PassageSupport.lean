module
public import Boundary.InletInverse
public import Boundary.Characteristics

/-!
# The part of the passage strip visited by a transported test

Contract the time coordinate of the compact terminal support by factors
in [0,1]. The resulting compact set is contained in the passage strip
together with its inlet. This avoids any regularity assumption on the
exit time near the endpoints of the inlet.
-/
@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary
open Set Spatial
open scoped ContDiff

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {S : ℝ}

namespace SteadyFlow
variable (v : SteadyFlow c)

theorem passage_support (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (hne : Ω.Nonempty) (S : ℝ) (φ : TestSpace Ω) :
    ContDiff ℝ ∞ (adjointTrace v S φ) ∧
    ∃ K : Set Plane, IsCompact K ∧ K ⊆ Ω ∪ c.ξ '' Ioo 1 2 ∧
      ∀ t ≤ S, ∀ r ∈ v.region, adjointTrace v S φ (t-r.1,r.2) ≠ 0 →
        Transit.entrance v.Φ c.ξ r ∈ K := by
  obtain ⟨hD,hbij,_⟩ := v.coordinates ho hk hne
  obtain ⟨hφ,hc,hs,_⟩ := representative_spec ho φ
  let F := Transit.entrance v.Φ c.ξ
  let b := v.region.indicator (representative Ω φ ∘ F)
  have hi := Transit.smooth_inverse hD hbij v.smooth v.nonsingular
  obtain ⟨hb,hbk,hbs⟩ := Transit.compact_pullback hD hbij v.smooth hi.continuousOn hφ hc hs
  let D := Icc (0:ℝ) 1 ×ˢ tsupport b
  let T : ℝ × Plane → Plane := fun q => (q.1*q.2.1,q.2.2)
  have ht : Continuous T := (continuous_fst.mul continuous_snd.fst).prodMk continuous_snd.snd
  have hlabel (q : ℝ × Plane) (hq : q ∈ D) : (T q).2 ∈ Ioo (1:ℝ) 2 :=
    (hbs hq.2).2.1
  have hfc : ContinuousOn (F ∘ T) D :=
    fun q hq => ((v.regular _ (hlabel q hq)).comp ht.continuousAt).continuousWithinAt
  refine ⟨hb.comp (Transit.smooth_reverseTime S),(F ∘ T) '' D,
    (isCompact_Icc.prod hbk.isCompact).image_of_continuousOn hfc,?_,?_⟩
  · rintro _ ⟨⟨a,r⟩,⟨ha,hr⟩,rfl⟩
    have hr' : r ∈ v.region := hbs hr
    rcases ha.1.eq_or_lt with e | hp
    · right
      exact ⟨r.2,hr'.2.1,by simp only [Function.comp_apply,F,T,Transit.entrance,
        ← (show (0:ℝ) = a from e),zero_mul,v.identity]⟩
    · left
      apply hbij.mapsTo
      exact ⟨mul_pos hp hr'.1,hr'.2.1,fun s h => hr'.2.2 s ⟨h.1,
        h.2.trans (mul_le_of_le_one_left hr'.1.le ha.2)⟩⟩
  · intro t ht' r hr hp
    let l := S-(t-r.1)
    have hrl : r.1 ≤ l := by unfold l; linarith
    have hl := hr.1.trans_le hrl
    have ha : r.1 / l ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hr.1.le hl.le,(div_le_one hl).mpr hrl⟩
    have hq : (l,r.2) ∈ tsupport b := subset_tsupport b hp
    refine ⟨(r.1/l,(l,r.2)),⟨ha,hq⟩,?_⟩
    simp only [Function.comp_apply,T,div_mul_cancel₀ _ hl.ne',Prod.mk.eta]
    rfl

end SteadyFlow
end LocalizedBoundary
