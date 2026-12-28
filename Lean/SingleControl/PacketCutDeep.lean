module
public import SingleControl.PacketCutPair
public import SingleControl.PacketCutSepProbe
public import SingleControl.PacketCutSepErrors
import Mathlib.Tactic.Linarith

/-! # Displacements from large initial depths

On deep starts the autonomous target path is constant. A finite script
stays within its approximation tolerance there, for each individual leg.
We concatenate scripts and translations, allowing a further independent
position error at every interface and around every observed position.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word Set

variable {J : Type} {U K : Set ℝ} {w : J → ℝ → ℝ} {j : J}
    {H L H' L' : Ham} {A κ d R T ε c A' κ' d' R' T' : ℝ}
    {F G : List (Leg U)} {b z x : Pt}

/-- Every deep start admits a complete execution within the given tube.
Its terminal point lies in the same tube by route_end. -/
def Quiet (b : Pt) (ε : ℝ) (F : List (Leg U)) : Prop :=
  ∀ z : Pt, 3 ≤ z.2 → ∃ y, Route b {p | dist p z ≤ 2*ε} F z y

theorem Active.deep (h : Active K w j H d (κ/2) T ε c F)
    (hl : Localized H A d R) (hr : R ≤ 2) (hk : κ ≤ 1)
    (ht : 0 < T) (he : 0 < ε) (i : J) {t : ℝ} (ht' : t ∈ K)
    (hz : 2 < z.2) :
    ∃ y, Route (w i t,t) {p | dist p z ≤ ε} F z y := by
  obtain ⟨n,hn,W,rfl,hm⟩ := h
  obtain ⟨u,h₀,hu,_,hpath⟩ := hm i t ht' z (by linarith)
  have hf := stationary hl.smooth hu
    (field_off_band hl.zero (Or.inr (by rw [h₀]; linarith)))
  obtain ⟨y,hy,_⟩ := flatten hpath ht hn he (by
    rw [h₀]
    linarith [min_le_left (κ/2) d])
  rw [h₀] at hy
  refine ⟨y,route_enlarge hy ?_⟩
  rintro p ⟨_,s,hs⟩
  rw [hf s,h₀] at hs
  exact hs.le

theorem quiet_append (he : ε ∈ Ioo (0:ℝ) 1)
    (hf : ∀ z : Pt, 2 < z.2 → ∃ y, Route b {p | dist p z ≤ ε} F z y)
    (hg : ∀ z : Pt, 2 < z.2 → ∃ y, Route b {p | dist p z ≤ ε} G z y) :
    Quiet b ε (F++G) := by
  intro z hz
  obtain ⟨y,hy⟩ := hf z (by linarith)
  have h₀ : dist y z ≤ ε := route_end hy
  obtain ⟨p,hp⟩ := hg y (by linarith [(abs_le.mp (coords h₀).2).1,he.2])
  refine ⟨p,(route_enlarge hy ?_).append (route_enlarge hp ?_)⟩
  · intro q hq
    exact le_trans (show dist q z ≤ ε from hq) (by linarith [he.1])
  · intro q hq
    exact (dist_triangle _ y _).trans (by linarith [show dist q y ≤ ε from hq])

/-- Both orientations of the same two Hamiltonian scripts. -/
theorem Pair.deep (h : Pair K w j H L A d R κ T ε F) (hk : κ ≤ 1)
    (i : J) {t : ℝ} (ht' : t ∈ K) :
    Quiet (w i t,t) ε F ∧ Quiet (w i t,t) ε (inverse F) := by
  obtain ⟨hl,hl',_,hr,_,_,ht,he,_,F,G,rfl,hF,hG⟩ := h
  rw [inverse_append]
  exact ⟨quiet_append he
    (fun _ hz => hF.forward.deep hl hr hk ht he.1 i ht' hz)
    (fun _ hz => hG.forward.deep hl' hr hk zero_lt_one he.1 i ht' hz),
    quiet_append he
    (fun _ hz => hG.backward.deep hl' hr hk zero_lt_one he.1 i ht' hz)
    (fun _ hz => hF.backward.deep hl hr hk ht he.1 i ht' hz)⟩

/-- A margin for arbitrary errors at individual observations. -/
def DeepTube (z : Pt) (ε : ℝ) : Set Pt :=
  {p | ∀ q : Pt, dist q p ≤ ε → 3 ≤ q.2 ∧ dist q z ≤ 2}

theorem deep_mem (hz : 5 ≤ z.2) (hx : dist x z + ε ≤ 2) :
    x ∈ DeepTube z ε := by
  intro q hq
  have hb : dist q z ≤ 2 := (dist_triangle q x z).trans (by linarith)
  exact ⟨by linarith [(abs_le.mp (coords hb).2).1],hb⟩

/-- A shift is a list of translation vectors with a common scale. -/
inductive DeepStep (U : Set ℝ) where
  | word (F : List (Leg U))
  | shift (θ : ℝ) (V : List Pt)

def DeepStep.admissible (b : Pt) (ε : ℝ) : DeepStep U → Prop
  | .word F => Quiet b ε F
  | .shift _ _ => True

def DeepStep.cost (ε : ℝ) : DeepStep U → ℝ
  | .word _ => 2*ε
  | .shift θ V => |θ| * (V.map norm).sum

def DeepStep.run (b z : Pt) (ε : ℝ) (x y : Pt) : DeepStep U → Prop
  | .word F => Route b (DeepTube z ε) F x y
  | .shift θ V => y = x + θ • V.sum ∧ ∀ v, Partial V v → x + θ • v ∈ DeepTube z ε

/-- At each junction the next stage must work for every nearby restart.
This also includes a last error after the final stage. -/
def DeepRun (b z : Pt) (ε : ℝ) : List (DeepStep U) → Pt → Prop
  | [], x => 3 ≤ x.2 ∧ dist x z ≤ 2
  | p :: ps, x => ∃ y, p.run b z ε x y ∧ ∀ q, dist q y ≤ ε → DeepRun b z ε ps q

theorem DeepStep.cost_nonneg (he : 0 ≤ ε) (p : DeepStep U) : 0 ≤ p.cost ε := by
  cases p with
  | word F => exact mul_nonneg two_pos.le he
  | shift θ V =>
    exact mul_nonneg (abs_nonneg θ)
      ((norm_nonneg V.sum).trans (Partial.bound (L := V) (Or.inl rfl)))

theorem DeepStep.execute {p : DeepStep U} (hz : 5 ≤ z.2) (he : 0 ≤ ε)
    (hp : p.admissible b ε) (hx : dist x z + p.cost ε + ε ≤ 2) :
    ∃ y, p.run b z ε x y ∧ dist y z ≤ dist x z + p.cost ε := by
  have hi {q : Pt} (h : dist q x ≤ p.cost ε) : dist q z ≤ dist x z + p.cost ε :=
    (dist_triangle q x z).trans (by linarith)
  have ht {q : Pt} (h : dist q x ≤ p.cost ε) : q ∈ DeepTube z ε :=
    deep_mem hz (by linarith [hi h])
  cases p with
  | word F =>
    obtain ⟨y,hy⟩ := (show Quiet b ε F from hp) x
      ((ht (q := x) (by rw [dist_self]; exact cost_nonneg he _)) x (by simpa using he)).1
    exact ⟨y,route_enlarge hy (fun _ h => ht h),hi (route_end hy)⟩
  | shift θ V =>
    have hv {v : Pt} (h : Partial V v) : dist (x + θ • v) x ≤ |θ| * (V.map norm).sum := by
      rw [add_comm,dist_add_self_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h.bound (abs_nonneg _)
    exact ⟨_,⟨rfl,fun _ h => ht (hv h)⟩,hi (hv (Or.inl rfl))⟩

theorem deep_run {ps : List (DeepStep U)} (hz : 5 ≤ z.2) (he : 0 ≤ ε)
    (hp : ∀ p ∈ ps, p.admissible b ε)
    (hx : dist x z + (ps.map fun p => p.cost ε + ε).sum ≤ 2) :
    DeepRun b z ε ps x := by
  induction ps generalizing x with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at hx
    exact ⟨by linarith [(abs_le.mp (coords hx).2).1],hx⟩
  | cons p ps ih =>
    have hn : 0 ≤ (ps.map fun p => p.cost ε + ε).sum :=
      List.sum_nonneg (fun _ h => by
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
        exact add_nonneg (q.cost_nonneg he) he)
    rw [List.map_cons,List.sum_cons] at hx
    obtain ⟨y,hy,hy'⟩ := DeepStep.execute hz he (hp p (by simp))
      (x := x) (by linarith)
    refine ⟨y,hy,fun q hq => ih (fun a ha => hp a (by simp [ha])) ?_⟩
    linarith [dist_triangle q y z]


theorem undo_length (V : List Pt) : ((undo V).map norm).sum = (V.map norm).sum := by
  simp only [undo,List.map_map,Function.comp_def,norm_neg,List.map_reverse,List.sum_reverse]

/-- One compiled pair with its cut, or the reversed itinerary.
The initial position may also be perturbed. -/
theorem Pair.deep_one (h : Pair K w j H L A d R κ T ε F) (hk : κ ≤ 1)
    (i : J) {t : ℝ} (ht' : t ∈ K) (he : ε < 1/32)
    {X : Pt} {θ : ℝ} (ht : 0 < θ) (hc : θ * ‖X‖ ≤ 1)
    (hz : 5 ≤ z.2) (hx : dist x z ≤ ε) :
    DeepRun (w i t,t) z ε [.word F,.shift θ [X]] x ∧
    DeepRun (w i t,t) z ε [.shift θ [-X],.word (inverse F)] x := by
  obtain ⟨hf,hb⟩ := h.deep hk i ht'
  have he' := (dist_nonneg (x := x) (y := z)).trans hx
  constructor
  · apply deep_run hz he'
    · simp [DeepStep.admissible,hf]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DeepStep.cost,
        abs_of_pos ht,add_zero]
      linarith
  · apply deep_run hz he'
    · simp [DeepStep.admissible,hb]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DeepStep.cost,
        abs_of_pos ht,norm_neg,add_zero]
      linarith

/-- Two pairs with independent depth thresholds. The probes can be
empty and may include arbitrarily many distinct translation legs. -/
theorem Pair.deep_two (h : Pair K w j H L A d R κ T ε F)
    (h' : Pair K w j H' L' A' d' R' κ' T' ε G) (hk : κ ≤ 1) (hk' : κ' ≤ 1)
    (i : J) {t : ℝ} (ht' : t ∈ K) (he : ε < 1/32)
    {X Y : Pt} {θ : ℝ} {V : List Pt} (ht : 0 < θ)
    (hc : θ * (‖X‖ + (V.map norm).sum + ‖Y‖) ≤ 1) (hz : 5 ≤ z.2) (hx : dist x z ≤ ε) :
    DeepRun (w i t,t) z ε [.word F,.shift θ [X],.shift θ V,.word G,.shift θ [Y]] x ∧
    DeepRun (w i t,t) z ε [.shift θ [-Y],.word (inverse G),.shift θ (undo V),
      .shift θ [-X],.word (inverse F)] x := by
  obtain ⟨hf,hb⟩ := h.deep hk i ht'
  obtain ⟨hg,ha⟩ := h'.deep hk' i ht'
  have he' := (dist_nonneg (x := x) (y := z)).trans hx
  constructor
  · apply deep_run hz he'
    · simp [DeepStep.admissible,hf,hg]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DeepStep.cost,
        abs_of_pos ht,add_zero]
      linarith
  · apply deep_run hz he'
    · simp [DeepStep.admissible,hb,ha]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,DeepStep.cost,
        abs_of_pos ht,norm_neg,add_zero,undo_length]
      linarith

/-- The band and coefficient estimates already pay the full translation
budget for the two-cut result. -/
theorem deep_budget {P : Type} [Fintype P] {BV : P → J → ℝ → Pt}
    {a θ M t : ℝ} {b : P → ℝ} {i : J} {X : Pt}
    (ht : 0 < θ) (hd : θ*d < 1/4) (hm : θ*M < 1/4)
    (hx : ‖X‖ ≤ M) (ha : 0 < a) (ha' : a*M < d/8) (hb : ∀ p, 0 ≤ b p)
    (hp : (∑ p, b p * ‖BV p i t‖) < d/128) :
    θ * (‖a • X‖ + ((Probe BV b i t).map norm).sum + ‖X‖) ≤ 1 := by
  have hv : ((Probe BV b i t).map norm).sum < d/128 := by
    simpa only [Probe,List.map_map,Function.comp_def,Finset.sum_map_toList,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb _)] using hp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  have ha'' := (mul_le_mul_of_nonneg_left hx ha.le).trans_lt ha'
  linarith only [mul_lt_mul_of_pos_left hv ht,mul_lt_mul_of_pos_left ha'' ht,
    mul_le_mul_of_nonneg_left hx ht.le,hd,hm]

variable {ps : List (DeepStep U)} {θ : ℝ}

/-- Read off the actual route and continue from any perturbed endpoint. -/
theorem DeepRun.word (h : DeepRun b z ε (.word F :: ps) x) :
    ∃ y, Route b (DeepTube z ε) F x y ∧ ∀ q, dist q y ≤ ε → DeepRun b z ε ps q := h

/-- All fractions of a cut, on either orientation. -/
theorem DeepRun.cut {X : Pt} (h : DeepRun b z ε (.shift θ [X] :: ps) x) :
    (∀ s ∈ Icc (0:ℝ) 1, x + θ • (s • X) ∈ DeepTube z ε) ∧
    ∀ q, dist q (x + θ • X) ≤ ε → DeepRun b z ε ps q := by
  obtain ⟨y,hy,hrest⟩ := h
  obtain ⟨rfl,hpart⟩ := hy
  refine ⟨fun s hs => hpart _ (Or.inr ⟨[],X,[],s,rfl,hs,by simp⟩),?_⟩
  simpa using hrest

/-- Independent errors on individual probe translations are allowed when
their cumulative bound fits the interface tolerance. -/
theorem DeepRun.probes {V : List Pt} {G : List (ℝ → Pt)} {δ : ℝ}
    (h : DeepRun b z ε (.shift θ V :: ps) x) (hd : 0 ≤ δ)
    (he : V.length * δ ≤ ε) (hg : ProbeErrors θ δ V G) :
    (∀ v, ProbeVisit G v → 3 ≤ (x+v).2 ∧ dist (x+v) z ≤ 2) ∧
    DeepRun b z ε ps (x + probeEnd G) := by
  obtain ⟨y,hy,hrest⟩ := h
  obtain ⟨rfl,hpart⟩ := hy
  constructor
  · intro v hv
    obtain ⟨p,hp,hq⟩ := hg.visit hd hv
    exact hpart p hp _ (by rw [dist_add_left]; exact hq.trans he)
  · apply hrest
    rw [dist_add_left]
    rw [List.Forall₂.length_eq hg] at he
    exact hg.endpoint.trans he

end SingleControl.PacketCut
