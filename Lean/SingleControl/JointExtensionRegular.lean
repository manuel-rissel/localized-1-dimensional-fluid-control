module
public import SingleControl.JointExtensionData

/-! # Extracting a regular subarc from the physical packet construction -/

@[expose] public noncomputable section
namespace SingleControl.Reflection
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
    {dom : Domain Ω Γ} {Y : H Ω} {φ : ℝ → ℝ}


/-- Retain the regular patch from the single-profile construction.
The regularity of this subarc is part of the paper's definition. -/
def RegularTraces (dom : Domain Ω Γ) (p : Densities c) (Y : H Ω) (φ : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < c.L ∧
    (∀ r ∈ Ioo a b, deriv p.u r ≠ 0) ∧
    ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ Ioo a b →
      Available dom c Y φ q

theorem regular_of_open {U : Set ℝ} (ho : IsOpen U) (hn : U.Nonempty)
    (hi : U ⊆ Ioo 0 c.L) (hd : ∀ r ∈ U, deriv p.u r ≠ 0)
    (hq : ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q → tsupport q ⊆ U →
      Available dom c Y φ q) :
    RegularTraces dom p Y φ := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨l,r,h,h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨a,ha,ha'⟩ := exists_between h.1
  obtain ⟨b,hb,hb'⟩ := exists_between h.2
  have hs : Ioo a b ⊆ U := (Ioo_subset_Ioo ha.le hb'.le).trans h'
  exact ⟨a,b,(hi (h' ⟨ha,ha'.trans h.2⟩)).1,ha'.trans hb,
    (hi (h' ⟨h.1.trans hb,hb'⟩)).2,fun y hy => hd y (hs hy),
    fun q he hc ht => hq q he hc (ht.trans hs)⟩

open SingleControl.Separate SingleControl.Inlet SingleControl.Signed

variable {t l₀ r₀ : ℝ} {I : Set ℝ}

/-- The separated packet argument, retaining the nonvanishing derivative
on the actual inverse branch before shrinking the support interval. -/
theorem regular_of_separated {B : Band p t} (h : Packets dom p Y B)
    (i : Fibre p t) (L : Finset (Probe I)) (hp : ∀ k ∈ L, Probe.permitted p (Signed.traces dom p Y) k)
    (hl : l₀ < r₀) (hi : Ioo l₀ r₀ ⊆ Ioo B.low B.high)
    (hw : ∀ i j, EqOn (B.W i) (B.W j) (Ioo l₀ r₀) ∨ ∀ u ∈ Ioo l₀ r₀, B.W i u ≠ B.W j u)
    (hs : ∀ i j, ∀ u ∈ Ioo l₀ r₀, B.Tied i j (Separate.Y dom p) (Separate.V dom p) L u → i = j) :
    RegularTraces dom p Y p.u := by
  have ht (j k : Fibre p t) (u) (hu : u ∈ Ioo l₀ r₀) :
      B.Tied j k (Separate.Y dom p) (Separate.V dom p) L u ↔ j = k :=
    ⟨hs j k u hu,by rintro rfl; exact ⟨rfl,rfl,fun _ _ => rfl⟩⟩
  obtain ⟨v,hv⟩ := nonempty_Ioo.mpr hl
  obtain ⟨a,b,ha,hb,hp'⟩ := h I L hp l₀ r₀ hl hi hw
    (fun j k u hu w hw' => (ht j k u hu).trans (ht j k w hw').symm) v hv i
  have hi' := hb.trans hi
  refine regular_of_open (branch_open B hi' i) ⟨_,mem_image_of_mem _ ha⟩ ?_ ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact positive_preimage p (B.positive.trans (hi' hu).1) (B.right u (hi' hu) i)
  · rintro _ ⟨u,hu,rfl⟩
    exact B.regular _ (hi' hu) _ (B.right u (hi' hu) i)
  intro φ hφ hc hsup
  obtain ⟨f,_,hf,hoff,hj⟩ := hp' φ hφ hc hsup
  suffices he : f = φ by rwa [← he]
  funext y
  by_cases hy : y ∈ B.a i '' Ioo a b
  · obtain ⟨u,hu,rfl⟩ := hy
    exact (hj i u hu).1 ((ht i i u (hb hu)).mpr rfl)
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsup h))]
  by_cases h : p.u y ∈ Ioo a b
  · obtain ⟨j,hj'⟩ := B.cover _ (hi' h) y rfl
    have hn : i ≠ j := by rintro rfl; exact hy ⟨_,h,hj'⟩
    exact hj' ▸ (hj j _ h).2 (mt (ht i j _ (hb h)).mp hn)
  exact hoff y h

theorem regular_of_packets {B : Band p t} (h : Packets dom p Y B) (i : Fibre p t) :
    RegularTraces dom p Y p.u := by
  let A := Signed.traces dom p Y
  obtain ⟨u,v,_,hi,l,r,hl,hs,L,hp,he⟩ := permitted_separation dom B A
    (fun _ hf _ hg => A.add_mem hf hg) A.zero_mem h.base
  exact regular_of_separated h i L hp hl (hs.trans hi)
    (fun j k => (he j k).1) (fun j k => (he j k).2)

theorem standard_regular (dom : Domain Ω Γ) (hY : ProfileLift p Y) :
    RegularTraces dom p Y p.u := by
  have build : Signed.OnGrid := Signed.CompactGrid.onGrid (Calibration.Clocked.compact Signed.physical_clock)
  obtain ⟨t, B, i, _⟩ := Separate.populated_band p
  have he : interior (closure Ω) = Ω := Subset.antisymm (SingleControl.Chart.regular_open dom)
    (dom.isOpen.interior_eq.symm.subset.trans (interior_mono subset_closure))
  generalize h : closure Ω = A at he
  subst Ω
  exact regular_of_packets (build.copies dom h hY B).packets i

end SingleControl.Reflection
