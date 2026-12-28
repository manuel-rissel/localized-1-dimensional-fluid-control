module
public import SingleControl.UniformReturnRide

/-! The common round trip, split exactly at the inserted displacement. -/

@[expose] public noncomputable section
namespace SingleControl.UniformReturn
open Set LocalizedBoundary LocalizedBoundary.Spatial MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {Ω Γ : Set Plane} {K ν T h C : ℝ}
open Planar.Interior Passage WallEvolution
namespace Bounded
variable {a b c l L R M : ℝ} {ι : Type} [Fintype ι] {w : ι → X Ω} {u v : ℝ → ι → ℝ → ℝ}
  {dom : Domain Ω Γ}
variable {J : Type} [MetricSpace J] [CompactSpace J]
  {N A : C(J,ℝ)} {Y : Motion Ω} {Z Z' : Curve Ω J} {S s t ε δ : ℝ}
  {x y : X Ω}
variable {D : Data Ω} {B : Set (Solenoidal Ω)} {hl : 0 < l}
  {k : VelocityInterpolation Ω K}
variable {p : Curve Ω J} {j : Labels Ω l L R T J} {H₀ : ℝ}
  {U : ℝ × J → Data Ω} {P : ℝ → Data Ω}
variable {f g u₀ : Family Ω l L R T} {r : ℝ}

theorem pair (dom : Domain Ω Γ) (k : VelocityInterpolation Ω K) (hl : 0 < l)
    (h₀ : 0 ≤ H₀) (hs : s ∈ Icc 0 S)
    (hB : IsCompact B) (hM : 0 < M) (hj : Matches j N B M) (hn : ∀ i, l ≤ N i)
    (hy : Energy.Along dom (initialSpace dom w hl L R T) Y 0 S)
    (hstart : view dom (Y.q 0) ∈ translations dom w hl L R T)
    (hend : view dom (Y.q S) ∈ translations dom w hl L R T)
    (hg : ∀ u ∈ Icc 0 S, Dominated dom k H₀ (Y.q u))
    (hz : Accurate dom N Y Z 0 S c) (hz' : Accurate dom N Y Z' s S c) :
    ∀ᶠ h : ℝ in 𝓝 0, 0 < h → ∀ a b, 0 ≤ a → b ≤ T → b-a = 2*S*h →
      ∃ r ∈ Icc a b, Ride dom w hl B M h H₀ c a r (target dom j Z S) (high dom j Y Z h s) ∧
        Ride dom w hl B M h H₀ c r b (high dom j Y Z' h s) (target dom j Z' S) := by
  filter_upwards [prepare K l hz.backward,prepare K l (hz.mono le_rfl hs.2),
    prepare K l hz'] with h hr hu hv hh a b ha hb htime
  let m := a + S*h
  let r := m + s*h
  have hS := hs.1.trans hs.2
  have ham : a ≤ m := le_add_of_nonneg_right (mul_nonneg hS hh.le)
  have hmr : m ≤ r := le_add_of_nonneg_right (mul_nonneg hs.1 hh.le)
  have hrb' : b-r = (S-s)*h := by unfold r m; linarith
  have hrb : r ≤ b := sub_nonneg.mp (hrb'.symm ▸ mul_nonneg (sub_nonneg.mpr hs.2) hh.le)
  have hrT := hrb.trans hb
  have hmT := hmr.trans hrT
  have hm := ha.trans ham
  have hg' (u : ℝ) (hu : u ∈ Icc 0 S) :
      Dominated dom k H₀ ((Y.backward S).q u) := (hg _ (reflect_time hu)).neg
  have p : Ride dom w hl B M h H₀ c a m (high dom j (Y.backward S) (Z.backward S) h 0)
      (high dom j (Y.backward S) (Z.backward S) h S) :=
    leg dom k hl hh h₀ ha hmT hS (by unfold m; ring) hB hM hj hn hy.backward hz.backward hg' hr
  have q := leg dom k hl hh h₀ hm hrT hs.1 (by unfold r; ring) hB hM hj hn
    (hy.mono le_rfl hs.2) (hz.mono le_rfl hs.2) (fun _ ht => hg _ (Icc_subset_Icc_right hs.2 ht)) hu
  have e : Ride dom w hl B M h H₀ c r b (high dom j Y Z' h s) (high dom j Y Z' h S) :=
    leg dom k hl hh h₀ (hm.trans hmr) hb hs.2 hrb' hB hM hj hn (hy.mono hs.1 le_rfl)
      hz' (fun _ ht => hg _ (Icc_subset_Icc_left hs.1 ht)) hv
  refine ⟨r,⟨ham.trans hmr,hrb⟩,?_,?_⟩
  · have e₁ := (backward_start hB hM hend).append p hh h₀ ha le_rfl ham hmT
    have e₂ := e₁.append (backward_switch hB hM hstart) hh h₀ ha ham le_rfl hmT
    exact e₂.append q hh h₀ ha ham hmr hrT
  exact e.append (forward_stop hB hM hend) hh h₀ (hm.trans hmr) hrb le_rfl hb

end Bounded
end SingleControl.UniformReturn
