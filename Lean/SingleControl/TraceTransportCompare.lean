module
public import SingleControl.TraceTransportFields

/-! # Lipschitz uniqueness and the first inlet contact for an arbitrary probe -/

@[expose] public noncomputable section
namespace SingleControl.TraceTransport
open Set Filter Topology LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff

open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.SignedRealization SingleControl.Separate

variable {Ω Γ C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s z : Switched.Stream}
  {q q' : ℝ → ℝ} {I : Law p} {X Z : Plane → Plane}

variable {t : ℝ} (g : Track dom p I) {x : Plane}

def Track.back : ℝ → Plane → Plane :=
  (motion dom p g.canonical).Φ

theorem Track.start_back (x : Plane) : g.back 0 x = x :=
  (motion dom p g.canonical).identity x

theorem Track.cont_back (x : Plane) :
    Continuous (fun t => g.back t x) :=
  (motion dom p g.canonical).joint.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem Track.stays (hY : ProfileLift p Y) (hx : x ∈ closure Ω) (ht : 0 ≤ t)
    (hs : ∀ r ∈ Icc 0 t, g.back r x ∉ inlet c) :
    g.back t x ∈ closure Ω ∧ (x ∈ Ω → g.back t x ∈ Ω) := by
  obtain ⟨hm,hz⟩ := g.canonical.valid dom Y hY {x} t isCompact_singleton
    (singleton_subset_iff.mpr hx) ht (by simp only [Set.forall_mem_singleton]; exact hs)
  exact ⟨hz (mem_singleton x),fun h => hm.stays ⟨mem_singleton x,h⟩⟩

/-- Uniqueness applies up to the first possible contact. In particular
nothing is assumed of the supplied trajectory outside the domain. -/
theorem Track.compare (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Ico 0 t, g.back r x ∉ inlet c) :
    EqOn (fun r => g.back r x) (fun r => g.path r x) (Icc 0 t) := by
  have hb := (g.cont_back x).continuousOn (s := Icc 0 t)
  have hp : ContinuousOn (fun r => g.path r x) (Icc 0 t) :=
    fun r _ => (g.curve x r).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := g.lip _ ((isCompact_Icc.image_of_continuousOn hb).union
    (isCompact_Icc.image_of_continuousOn hp))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => -g.Z)
    (s := fun _ => _ ∪ _) (fun _ _ => hM) hb ?_ ?_ hp
    (fun r _ => (g.curve x r).hasDerivWithinAt) ?_ ((g.start_back x).trans (g.start x).symm)
  · intro r hr
    have hm := (g.stays hY hx hr.1 (fun u hu => hs u ⟨hu.1,hu.2.trans_lt hr.2⟩)).1
    rw [← g.field hm]
    exact ((motion dom p g.canonical).curve x r).hasDerivWithinAt
  · exact fun r hr => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self hr))
  exact fun r hr => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self hr))

theorem Track.clear (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Icc 0 g.duration, g.path r x ∉ inlet c) :
    ∀ r ∈ Icc 0 g.duration, g.back r x ∉ inlet c := by
  intro r hr hn
  let S := Icc 0 g.duration ∩ (fun t => g.back t x) ⁻¹' inlet c
  have hc : IsCompact S :=
    isCompact_Icc.inter_right ((Signed.inlet_closed c).preimage (g.cont_back x))
  obtain ⟨s,h,hm⟩ := hc.exists_isMinOn ⟨r,hr,hn⟩ continuous_id.continuousOn
  have h' : ∀ t ∈ Ico 0 s, g.back t x ∉ inlet c := by
    intro t ht he
    exact ht.2.not_ge (hm (show t ∈ S from ⟨⟨ht.1,ht.2.le.trans h.1.2⟩,he⟩))
  apply hs s h.1
  have he : g.back s x = g.path s x := g.compare hY hx h' (right_mem_Icc.mpr h.1.1)
  rw [← he]
  exact h.2

theorem Track.safe (hY : ProfileLift p Y) (hx : x ∈ closure Ω)
    (hs : ∀ r ∈ Icc 0 g.duration, g.path r x ∉ inlet c) (ht : t ∈ Icc 0 g.duration) :
    g.back t x = g.path t x ∧ g.path t x ∈ closure Ω ∧ (x ∈ Ω → g.path t x ∈ Ω) := by
  have h := g.clear hY hx hs
  have he : g.back t x = g.path t x := g.compare hY hx (fun r hr => h r (Ico_subset_Icc_self hr)) ht
  rw [← he]
  exact ⟨rfl,g.stays hY hx ht.1 (fun r hr => h r (Icc_subset_Icc_right ht.2 hr))⟩

end SingleControl.TraceTransport
