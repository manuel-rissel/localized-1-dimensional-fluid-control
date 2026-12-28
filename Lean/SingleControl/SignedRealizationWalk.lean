module
public import SingleControl.SignedRealizationPair

/-! # Signed wall amplitudes and cleared lists of probe and wave motions -/

@[expose] public noncomputable section
namespace SingleControl.SignedRealization
open Set Filter Metric MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Reversal SingleControl.JointWall SingleControl.Bracket
open SingleControl.Cone.Rough SingleControl.Reset Planar.ArcControl
open SingleControl.Signed (Approximable Played Links through continuous_moves zero_field inlet_closed
  disjoint move_sub scalar Positive positive_source positive_weighted field_neg extend_clear)
open scoped Topology ContDiff

variable {Ω Γ E C D K : Set Plane} {c : Arcs Ω Γ} {p : Densities c}
  {dom : Domain Ω Γ} {Y : H Ω} {ψ χ : Plane → ℝ} {s : Switched.Stream}
  {r t ε δ a : ℝ} {φ : ℝ → ℝ} {l u v : Cut.Passage Ω}

variable {I : Law p}


open SingleControl.CollarWave SingleControl.Pulse.Cartesian
open SingleControl.Signed (waves forward_waves reverse_walk forward_walk sweep sweep_of_walk
  level flipped chain chain_kick)
variable {L R θ : ℝ} {f : Frame L} {U : Set ℝ} {w : Wall L U}
  {a₀ : Aligned f c θ} {B : Inlet.Band p t} {ho : IsOpen U}
  {hi : U ⊆ Ioo B.low B.high}

def Law.wall (I : Law p) (a : Aligned f c θ) (B : Inlet.Band p t)
    (ho : IsOpen U) (hs : U ⊆ Ioo B.low B.high) : Wall L U :=
  a.physical p I.trace ho (fun _ hu => B.positive.trans (hs hu).1)
    (fun _ hu => B.regular _ (hs hu))

def Law.signal (I : Law p) (q : Separate.Level U) (y : ℝ) := I.φ y * q.q (p.u y)

theorem level_cone (I : Law p) (q : Separate.Level U) :
    Positive p I.φ (I.signal q) ∧ Inlet.Trace c (I.signal q) :=
  ⟨⟨q.q,q.smooth.continuous.measurable,q.nonneg,fun _ => rfl⟩,
    I.trace.smooth.mul (q.smooth.comp p.smooth_u),
    fun y hy => by simp [Law.signal,I.trace.off y hy]⟩

variable {b : List (Probe I × ℝ)} {m : Cut.OutwardLift p Y}
/-- The first entry acts first on the backward trajectory. -/
def walk (dom : Domain Ω Γ) (p : Densities c) {I : Law p} : List (Probe I × ℝ) → Plane → Plane
  | [] => id
  | (k,t) :: b => walk dom p b ∘ (motion dom p k).Φ t


def eligible (b : List (Probe I × ℝ)) := ∀ z ∈ b, 0 ≤ z.2

def path_clear (dom : Domain Ω Γ) (p : Densities c) {I : Law p} (C : Set Plane) :
    List (Probe I × ℝ) → Prop
  | [] => True
  | (k,t) :: b => (∀ x ∈ C, ∀ r ∈ Icc 0 t, (motion dom p k).Φ r x ∉ inlet c) ∧
      path_clear dom p ((motion dom p k).Φ t '' C) b

theorem walk_forward (hY : ProfileLift p Y) (hc : IsCompact C) (hi : C ⊆ closure Ω)
    (he : eligible b) (hs : path_clear dom p C b) :
    Move dom p Y I C (walk dom p b) ∧ MapsTo (walk dom p b) C (closure Ω) := by
  induction b generalizing C with
  | nil => exact ⟨identity dom p Y I C,fun _ hx => hi hx⟩
  | cons z b ih =>
    obtain ⟨k,t⟩ := z
    have h := he (k,t) List.mem_cons_self
    obtain ⟨hm,hp⟩ := k.valid dom Y hY C t hc hi h hs.1
    have h' : eligible b := fun z hz => he z (List.mem_cons_of_mem _ hz)
    obtain ⟨hf,hg⟩ := ih (hc.image hm.cont) (image_subset_iff.mpr hp) h' hs.2
    exact ⟨hm.comp hf,fun _ hx => hg (mem_image_of_mem _ hx)⟩

/-- Exact active set and backward map of the physical impulse. The list
starts at the points surviving the cut, and is read in backward order. -/
theorem walk_kick (hY : ProfileLift p Y) (hcut : Cut.realizes m dom) (hL : 0 < L)
    (he : eligible b) (hs : path_clear dom p (Cut.initial m.flow (closure Ω) L) b) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω L ∧
      v.back = walk dom p b ∘ m.flow.Φ (-L) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-L) L := by
  have h := (walk_forward hY (Cut.compact m.flow dom.bounded hL.le)
    (Cut.initial_sub m.flow (Ω := closure Ω) hL.le) he hs).1
  let l := Cut.last m.flow dom.isOpen L hL.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) L) :=
    fun _ hx => (Cut.accepted m.flow hL.le hx).1
  refine ⟨h.passage l hm,rfl,rfl,?_⟩
  intro a d T η ε
  exact h.kick hY hcut hL

/-- The probe list can also precede an already verified backward move.
This models the lift succeeding the probes in physical time. -/
theorem walk_after {w : Plane → Plane} (hY : ProfileLift p Y)
    (h : Move dom p Y I C w) (hc : IsCompact C) (hi : MapsTo w C (closure Ω))
    (he : eligible b) (hs : path_clear dom p (w '' C) b) :
    Move dom p Y I C (walk dom p b ∘ w) :=
  h.comp (walk_forward hY (hc.image h.cont) (image_subset_iff.mpr hi) he hs).1

/-- The wave is run backward on the test set. Its reversed stream has
positive sign and matches the original arc, including the zero data off it. -/
theorem wave_weighted (b : CollarWave.Band f Ω E δ R)
    (A : Action (I.wall a₀ B ho hi) f Ω) :
    Weighted p (I.signal (level A)) (flipped A) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change planarLap (-A.g.ψ) x = 0
    simpa [neg_one_smul,show planarLap A.g.ψ x = 0 from A.harmonic x hx] using
      lap_scale (-1) A.g.smooth x
  · intro y hy
    change -A.g.ψ (c.ξ y) = p.u y ^ 2 * (I.φ y * A.coeff (p.u y))
    rw [← a₀.point y (Ioo_subset_Icc_self hy),A.trace]
    change -(-(fullTrace f θ p.u (θ+y))^2 * fullTrace f θ I.φ (θ+y) *
      A.coeff (fullTrace f θ p.u (θ+y))) = _
    rw [a₀.exact_trace hy,a₀.exact_trace hy]
    ring
  intro x hx hn
  rw [b.wall] at hx
  obtain ⟨s,rfl⟩ := hx
  have hz : fullTrace f θ p.u s = 0 := by
    change p.u (label f θ s) = 0
    apply p.in_off
    intro hy
    exact hn ⟨_,hy,(a₀.point_of_positive (s := s) (p := p) (p.in_pos _ hy)).symm⟩
  change -A.g.ψ (f.point s) = 0
  rw [A.trace]
  change -(-(fullTrace f θ p.u s)^2 * fullTrace f θ I.φ s * A.coeff (fullTrace f θ p.u s)) = 0
  simp [hz]

theorem wave_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (A : Action (I.wall a₀ B ho hi) f Ω) (hc : IsCompact C) (hC : C ⊆ closure Ω)
    (hs : ∀ x ∈ C, ∀ r ∈ Icc (0:ℝ) 1, A.path (-1) x r ∉ inlet c) :
    Move dom p Y I C (A.flow.Φ (-1)) ∧ MapsTo (A.flow.Φ (-1)) C (closure Ω) := by
  let g := SingleControl.Chart.reverse A.flow
  have hw := wave_weighted b A
  have hz : EqOn g.Z (Extension.field (flipped A).ψ) (closure Ω) :=
    fun x hx => g.agree x hx
  have hg := positive_source (g := g) hw hz
  have hs' : ∀ x ∈ C, ∀ r ∈ Icc (0:ℝ) 1, g.Φ r x ∉ inlet c := by
    intro x hx r hr
    change A.flow.Φ (-r) x ∉ inlet c
    simpa only [Action.path,neg_one_mul] using hs x hx r hr
  refine subdivide g ?_ hc hC zero_le_one hs'
  intro D hD hD' d hd hclear
  have hm := positive_move (dom := dom) (g := g) hY (level_cone I (level A)).1
    (level_cone I (level A)).2 hw hd hz hD hD' hclear
  exact ⟨hm,SingleControl.Chart.preserve dom (inlet_closed c).isOpen_compl
    (disjoint c) (.flow g hg d hclear) hD'⟩

theorem sweep_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    {A : List (Action (I.wall a₀ B ho hi) f Ω)} (hc : IsCompact C)
    (hC : C ⊆ closure Ω) (hs : ∀ x ∈ C, sweep (inlet c)ᶜ A x) :
    Move dom p Y I C (waves A) ∧ MapsTo (waves A) C (closure Ω) := by
  induction A generalizing C with
  | nil => exact ⟨identity dom p Y I C,fun _ hx => hC hx⟩
  | cons a A ih =>
    obtain ⟨hm,hp⟩ := wave_move (dom := dom) hY b a hc hC (fun x hx => (hs x hx).1)
    have hs' : ∀ x ∈ a.flow.Φ (-1) '' C, sweep (inlet c)ᶜ A x := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hs x hx).2
    obtain ⟨hm',hp'⟩ := ih (hc.image hm.cont) (image_subset_iff.mpr hp) hs'
    exact ⟨hm.comp hm',fun _ hx => hp' (mem_image_of_mem _ hx)⟩

theorem collar_move (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    {A : List (Action (I.wall a₀ B ho hi) f Ω)} (hc : IsCompact C)
    (hC : C ⊆ closure Ω) (hs : ∀ x ∈ C, ∃ y, Walk (-1) (inlet c)ᶜ A x y) :
    Move dom p Y I C (waves A) ∧ MapsTo (waves A) C (closure Ω) :=
  sweep_move hY b hc hC (fun x hx => sweep_of_walk (hs x hx).choose_spec)

variable {m : Cut.OutwardLift p Y} {ℓ ℓ' : ℝ}
  {A A' : List (Action (I.wall a₀ B ho hi) f Ω)}
  {P : List (Probe I × ℝ)}


/-- The list of probes acts before the list of waves in physical time.
Both lists are supplied in backward test order. -/
theorem collar_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y)
    (he : eligible P)
    (hp : path_clear dom p (waves A '' Cut.initial m.flow (closure Ω) ℓ) P) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ ∧
      v.back = (walk dom p P ∘ waves A) ∘ m.flow.Φ (-ℓ) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-ℓ) ℓ := by
  have hc := Cut.compact m.flow dom.bounded hℓ.le
  obtain ⟨hw,hw'⟩ := collar_move (dom := dom) hY b hc (Cut.initial_sub m.flow hℓ.le) hs
  have h := walk_after hY hw hc hw' he hp
  let l := Cut.last m.flow dom.isOpen ℓ hℓ.le
  have hm : MapsTo l.back l.active (Cut.initial m.flow (closure Ω) ℓ) :=
    fun _ hx => (Cut.accepted m.flow hℓ.le hx).1
  refine ⟨h.passage l hm,rfl,rfl,?_⟩
  intro a d T η ε
  exact h.kick hY hcut hℓ

theorem wave_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ)
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y) :
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ ∧
      v.back = waves A ∘ m.flow.Φ (-ℓ) ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-ℓ) ℓ := by
  exact collar_kick (P := ([] : List (Probe I × ℝ))) hY b hcut hℓ hs
    (by simp [eligible]) (by simp [path_clear])

theorem two_kick (hY : ProfileLift p Y) (b : CollarWave.Band f Ω E δ R)
    (hcut : Cut.realizes m dom) (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ')
    (hs : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ, ∃ y, Walk (-1) (inlet c)ᶜ A x y)
    (hs' : ∀ x ∈ Cut.initial m.flow (closure Ω) ℓ', ∃ y, Walk (-1) (inlet c)ᶜ A' x y)
    (he : eligible P)
    (hp : path_clear dom p (waves A' '' Cut.initial m.flow (closure Ω) ℓ') P) :
    let step₁ := waves A ∘ m.flow.Φ (-ℓ)
    let step₂ := (walk dom p P ∘ waves A') ∘ m.flow.Φ (-ℓ')
    ∃ v : Cut.Passage Ω, v.active = Cut.finalSet m.flow Ω ℓ' ∩ step₂ ⁻¹' Cut.finalSet m.flow Ω ℓ ∧
      v.back = step₁ ∘ step₂ ∧
      Mesh.Kick dom c Y I.φ (v.operator dom.isOpen) (-(ℓ+ℓ')) (ℓ+ℓ') := by
  obtain ⟨u,hu,hu',hku⟩ := wave_kick hY b hcut hℓ hs
  obtain ⟨v,hv,hv',hkv⟩ := collar_kick hY b hcut hℓ' hs' he hp
  refine ⟨chain u v,by simp only [chain,hu,hv,hv'],by simp only [chain,hu',hv'],?_⟩
  intro a d T η ε
  exact chain_kick hku hkv

/-- Execute the physical probe fields in the opposite order to the
backward diagnostic list, with the sign of the clock reversed. -/
def advance (dom : Domain Ω Γ) (p : Densities c) {I : Law p} : List (Probe I × ℝ) → Plane → Plane
  | [] => id
  | (k,t) :: P => (motion dom p k).Φ (-t) ∘ advance dom p P

theorem advance_walk (P : List (Probe I × ℝ)) (x : Plane) :
    advance dom p P (walk dom p P x) = x := by
  induction P generalizing x with
  | nil => rfl
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    rw [advance,walk,Function.comp_apply,Function.comp_apply,ih,← (motion dom p k).group,
      neg_add_cancel,(motion dom p k).identity]

theorem walk_advance (P : List (Probe I × ℝ)) (x : Plane) :
    walk dom p P (advance dom p P x) = x := by
  induction P generalizing x with
  | nil => rfl
  | cons k P ih =>
    obtain ⟨k,t⟩ := k
    rw [advance,walk,Function.comp_apply,Function.comp_apply,← (motion dom p k).group,
      add_neg_cancel,(motion dom p k).identity,ih]

end SingleControl.SignedRealization
