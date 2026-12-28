module
public import SingleControl.PassageLimit
public import SingleControl.Hamiltonian

/-! # The final cut can be made uniformly small after a Hamiltonian motion -/
@[expose] public noncomputable section
namespace SingleControl.Hamilton
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology

variable {Ω Γ : Set Plane} {f : Plane → Plane}

theorem Allowed.global_area (h : Allowed Ω f) : MeasurePreserving f volume volume := by
  induction h with
  | identity => exact MeasurePreserving.id _
  | flow _ _ _ g t => exact (Switched.generator g le_rfl).area t
  | comp _ _ h k => exact h.comp k

theorem Allowed.inside (dom : Domain Ω Γ) (h : Allowed Ω f) : MapsTo f Ω Ω := by
  induction h with
  | identity => exact mapsTo_id _
  | flow h _ hs g t => exact Planar.Interior.Transport.preserves dom g h (wall dom hs) t
  | comp _ _ h k => exact h.comp k

theorem Allowed.continuous (h : Allowed Ω f) : Continuous f := by
  induction h with
  | identity => exact continuous_id
  | flow _ _ _ g t => exact (Switched.generator g le_rfl).spatial t |>.continuous
  | comp _ _ h k => exact h.comp k

end SingleControl.Hamilton

namespace SingleControl.Cut
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial Hamilton
open scoped Topology

variable {Ω Γ : Set Plane} {X : Plane → Plane} {A : ℝ}
    (g : Switched.Generator X A) {f : Plane → Plane}

def last (ho : IsOpen Ω) (L : ℝ) (hl : 0 ≤ L) : Passage Ω where
  active := finalSet g Ω L
  back := g.Φ (-L)
  meas := meas g ho _
  area := g.area _
  stays := fun _ hx => hx L ⟨hl,le_rfl⟩

def whole (dom : Domain Ω Γ) (hf : Allowed Ω f) : Passage Ω :=
  ⟨Ω,f,dom.isOpen.measurableSet,hf.global_area,hf.inside dom⟩

def after (dom : Domain Ω Γ) (hf : Allowed Ω f) (L : ℝ) (hl : 0 ≤ L) : Passage Ω :=
  let p := last g dom.isOpen L hl
  ⟨p.active,f ∘ p.back,p.meas,hf.global_area.comp p.area,(hf.inside dom).comp p.stays⟩

theorem whole_eq (dom : Domain Ω Γ) (hf : Allowed Ω f) (u : Vorticity Ω) :
    (whole dom hf).operator dom.isOpen u = Grid.pull (hf.area dom) u := by
  apply Lp.ext
  refine ((whole dom hf).act_ae dom.isOpen u).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving u (hf.area dom)).symm
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  exact indicator_of_mem hx _

theorem vanishing (dom : Domain Ω Γ) (hf : Allowed Ω f)
    {L : ℕ → ℝ} (hl : ∀ n, 0 ≤ L n) (ht : Tendsto L atTop (𝓝 0))
    {C : Set (Vorticity Ω)} (hc : IsCompact C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ C,
      ‖(after g dom hf (L n) (hl n)).operator dom.isOpen u - Grid.pull (hf.area dom) u‖ < ε := by
  simp_rw [← whole_eq dom hf]
  refine Passage.uniform (p := fun n => after g dom hf (L n) (hl n)) dom ?_ hc he
  filter_upwards [ae_restrict_mem dom.isOpen.measurableSet] with x hx
  refine ⟨?_,fun _ => ?_⟩
  · exact (ht.eventually (eventually_mem g dom.isOpen hx)).mono fun n hn => iff_of_true hn hx
  · have ht' : Tendsto (fun n => g.Φ (-L n) x) atTop (𝓝 x) := by
      have hc' : Continuous (fun s => g.Φ (-s) x) :=
        g.joint.continuous.comp (continuous_id.neg.prodMk continuous_const)
      simpa only [Function.comp_def,neg_zero,g.identity] using (hc'.tendsto 0).comp ht
    exact (hf.continuous.tendsto x).comp ht'

end SingleControl.Cut
