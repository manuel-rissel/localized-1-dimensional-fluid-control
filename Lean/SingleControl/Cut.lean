module
public import SingleControl.FlowClock
public import Boundary.SwitchedFlow
import Mathlib.Tactic.Linarith

/-! # The last passage in the small reversal construction -/
@[expose] public noncomputable section
namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {X : Plane → Plane} {A L : ℝ} (g : Switched.Generator X A) {Ω : Set Plane}

def initial (Ω : Set Plane) (L : ℝ) := {x | ∀ t ∈ Icc 0 L, g.Φ t x ∈ Ω}
def finalSet (Ω : Set Plane) (L : ℝ) := {x | ∀ t ∈ Icc 0 L, g.Φ (-t) x ∈ Ω}

theorem initial_sub (hL : 0 ≤ L) : initial g Ω L ⊆ Ω := by
  intro x hx
  simpa only [g.identity] using hx 0 ⟨le_rfl,hL⟩

theorem terminal_sub (hL : 0 ≤ L) : finalSet g Ω L ⊆ Ω := by
  intro x hx
  simpa only [neg_zero,g.identity] using hx 0 ⟨le_rfl,hL⟩

theorem compact (hb : Bornology.IsBounded Ω) (hL : 0 ≤ L) :
    IsCompact (initial g (closure Ω) L) := by
  apply hb.isCompact_closure.of_isClosed_subset _ (initial_sub g hL)
  have h : initial g (closure Ω) L = ⋂ t ∈ Icc 0 L, g.Φ t ⁻¹' closure Ω := by
    ext; simp [initial]
  rw [h]
  exact isClosed_biInter fun t _ => isClosed_closure.preimage (g.spatial t).continuous

theorem meas (ho : IsOpen Ω) (L : ℝ) : MeasurableSet (finalSet g Ω L) :=
  Switched.safe_closed ho continuous_const
    (g.joint.continuous.comp (continuous_fst.neg.prodMk continuous_snd))

theorem forward {x : Plane} (hx : x ∈ initial g Ω L) :
    g.Φ L x ∈ finalSet g Ω L := by
  intro t ht
  rw [← g.add]
  exact hx _ ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem backward {x : Plane} (hx : x ∈ finalSet g Ω L) :
    g.Φ (-L) x ∈ initial g Ω L := by
  intro t ht
  rw [← g.add,show t + -L = -(L-t) by ring]
  exact hx _ ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem image (Ω : Set Plane) (L : ℝ) :
    g.Φ L '' initial g Ω L = finalSet g Ω L := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact forward g hx
  exact fun x hx => ⟨_,backward g hx,by rw [← g.add,add_neg_cancel,g.identity]⟩

theorem eventually_mem (ho : IsOpen Ω) {x : Plane} (hx : x ∈ Ω) :
    ∀ᶠ L in 𝓝 (0:ℝ), x ∈ finalSet g Ω L := by
  have hc : Continuous (fun t => g.Φ (-t) x) :=
    g.joint.continuous.comp (continuous_id.neg.prodMk continuous_const)
  have he := (hc.tendsto 0).eventually (ho.mem_nhds
    (show g.Φ (-0) x ∈ Ω by simpa [g.identity]))
  obtain ⟨ε,hp,h⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [gt_mem_nhds hp] with l hl
  intro t ht
  exact h (by simpa [Real.dist_eq,abs_of_nonneg ht.1] using ht.2.trans_lt hl)

end SingleControl.Cut
