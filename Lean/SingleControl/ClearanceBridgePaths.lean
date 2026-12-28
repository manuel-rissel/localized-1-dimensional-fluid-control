module
public import SingleControl.ClearanceBridgeLeg

/-! # The supplied extension agrees with the canonical path up to the cut -/

@[expose] public noncomputable section
namespace SingleControl.ClearanceBridge
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology InnerProductSpace

open Planar.ArcControl SingleControl.Cone.Rough SingleControl.JointWall SingleControl.Wall SingleControl.Reset

variable {Ω Γ : Set Plane} {ν T a b t d η ε L : ℝ} {c : Arcs Ω Γ} {p : Densities c}
  {α β φ : ℝ → ℝ} {dom : Domain Ω Γ} {Y : H Ω} {K : Type} [TopologicalSpace K]

open SingleControl.TransportBridge SingleControl.SignedRealization

variable {I : Law p} {m : Cut.OutwardLift p Y} {l v : Cut.Passage Ω}

open SingleControl.Reversal

variable (g : Leg dom p Y I) {x : Plane}

def Leg.back (hY : ProfileLift p Y) : ℝ → Plane → Plane :=
  (motion dom p (g.canonical hY)).Φ

theorem Leg.start_back (hY : ProfileLift p Y) (x : Plane) : g.back hY 0 x = x :=
  (motion dom p (g.canonical hY)).identity x

theorem Leg.cont_back (hY : ProfileLift p Y) (x : Plane) :
    Continuous (fun t => g.back hY t x) :=
  (motion dom p (g.canonical hY)).joint.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem Leg.valid (hY : ProfileLift p Y) (hx : x ∈ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ r ∈ Icc 0 t, g.back hY r x ∉ inlet c) :
    g.back hY t x ∈ closure Ω ∧ (x ∈ Ω → g.back hY t x ∈ Ω) := by
  obtain ⟨hm,hz⟩ := (g.canonical hY).valid dom Y hY {x} t isCompact_singleton
    (singleton_subset_iff.mpr hx) ht (by simp only [Set.forall_mem_singleton]; exact hs)
  exact ⟨hz (mem_singleton x),fun h => hm.stays ⟨mem_singleton x,h⟩⟩

/-- Uniqueness applies up to the first possible contact. In particular
nothing is assumed of the supplied trajectory outside the domain. -/
theorem Leg.compare (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Ico 0 t, g.back hY r x ∉ inlet c) :
    EqOn (fun r => g.back hY r x) (fun r => g.path r x) (Icc 0 t) := by
  have hb := (g.cont_back hY x).continuousOn (s := Icc 0 t)
  have hp : ContinuousOn (fun r => g.path r x) (Icc 0 t) :=
    fun r _ => (g.curve x r).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := g.lip _ ((isCompact_Icc.image_of_continuousOn hb).union
    (isCompact_Icc.image_of_continuousOn hp))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => -g.Z)
    (s := fun _ => _ ∪ _) (fun _ _ => hM) hb ?_ ?_ hp
    (fun r _ => (g.curve x r).hasDerivWithinAt) ?_ ((g.start_back hY x).trans (g.start x).symm)
  · intro r hr
    have hm := (g.valid hY hx hr.1 (fun u hu => hs u ⟨hu.1,hu.2.trans_lt hr.2⟩)).1
    rw [← g.field hY hm]
    exact ((motion dom p (g.canonical hY)).curve x r).hasDerivWithinAt
  · exact fun r hr => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self hr))
  exact fun r hr => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self hr))

theorem Leg.clear (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Icc 0 g.duration, g.path r x ∉ inlet c) :
    ∀ r ∈ Icc 0 g.duration, g.back hY r x ∉ inlet c := by
  intro r hr hn
  let S := Icc 0 g.duration ∩ (fun t => g.back hY t x) ⁻¹' inlet c
  have hc : IsCompact S :=
    isCompact_Icc.inter_right ((Signed.inlet_closed c).preimage (g.cont_back hY x))
  obtain ⟨s,h,hm⟩ := hc.exists_isMinOn ⟨r,hr,hn⟩ continuous_id.continuousOn
  have h' : ∀ t ∈ Ico 0 s, g.back hY t x ∉ inlet c := by
    intro t ht he
    exact ht.2.not_ge (hm (show t ∈ S from ⟨⟨ht.1,ht.2.le.trans h.1.2⟩,he⟩))
  apply hs s h.1
  have he : g.back hY s x = g.path s x := g.compare hY hx h' (right_mem_Icc.mpr h.1.1)
  rw [← he]
  exact h.2

theorem Leg.safe (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Icc 0 g.duration, g.path r x ∉ inlet c) (ht : t ∈ Icc 0 g.duration) :
    g.back hY t x = g.path t x ∧ g.path t x ∈ closure Ω ∧ (x ∈ Ω → g.path t x ∈ Ω) := by
  have h := g.clear hY hx hs
  have he : g.back hY t x = g.path t x := g.compare hY hx (fun r hr => h r (Ico_subset_Icc_self hr)) ht
  rw [← he]
  exact ⟨rfl,g.valid hY hx ht.1 (fun r hr => h r (Icc_subset_Icc_right ht.2 hr))⟩

end SingleControl.ClearanceBridge
