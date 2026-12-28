module
public import SingleControl.PacketCutOne
public import SingleControl.PacketCutInverseUnique
import Mathlib.Tactic.Linarith

/-! # Endpoint survival versus uniform tube survival -/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open WavePacket WavePacket.Word Set

variable {U : Set ℝ} {F G : List (Leg U)} {b z y x X Y : Pt} {L : List Pt}
  {θ γ ε : ℝ} {P : Pt → Prop}

/-- A very weak test: just a route, a perturbed restart, and survival
at the end of the outward translation. -/
def Exit (b : Pt) (G : List (Leg U)) (Y : Pt) (θ ε : ℝ) (x y : Pt) : Prop :=
  ∃ q t : Pt, Route b univ G x q ∧ dist t q ≤ ε ∧ dist y (t + θ • Y) ≤ ε ∧ 0 ≤ y.2

def Survives (b : Pt) (F G : List (Leg U)) (X : Pt) (L : List Pt) (Y : Pt)
    (θ ε : ℝ) (z y : Pt) : Prop :=
  ∃ p v : Pt, Exit b F X θ ε z p ∧ dist v (p + θ • L.sum) ≤ ε ∧ Exit b G Y θ ε v y

theorem Robust.any_run (h : Robust b F z γ ε P) {C : Set Pt}
    (hr : Route b C F z x) (hy : dist y x ≤ ε) : P y := by
  obtain ⟨u,hu,hq⟩ := h
  rw [route_unique hr hu] at hy
  exact hq _ hy

/-- At most one inequality per cut is needed to rule out survival. -/
theorem Exit.test (h : Exit b F X θ ε z y) (hr : Robust b F z γ ε P) :
    ∃ t, P t ∧ ¬ Lost X t θ ε ∧ dist y (t + θ • X) ≤ ε := by
  obtain ⟨q,t,hq,ht,hy,hp⟩ := h
  exact ⟨t,hr.any_run hq ht,fun h => hp.not_gt (h y hy),hy⟩

/-- Adversarial endpoint displacements may depend on the exact incident
position. The index records the stage, starting at zero. -/
def Errors (ε : ℝ) (E : ℕ → Pt → Pt) : Prop := ∀ n p, dist (E n p) p ≤ ε

theorem Errors.id (he : 0 ≤ ε) : Errors ε (fun _ p => p) :=
  fun _ _ => by simpa using he

def ExitWith (b : Pt) (G : List (Leg U)) (Y : Pt) (θ ε γ : ℝ)
    (E : ℕ → Pt → Pt) (n : ℕ) (x y : Pt) : Prop :=
  ∃ q, Route b (Safe x γ ε 23) G x q ∧
    Cut Y (E n q) θ (1/2) ε (fun _ => True) ∧
    y = E (n+1) (E n q + θ • Y)

def SurvivesWith (b : Pt) (F G : List (Leg U)) (X : Pt) (L : List Pt) (Y : Pt)
    (θ ε γ d : ℝ) (E : ℕ → Pt → Pt) (z y : Pt) : Prop :=
  ∃ p, Route b (Safe z γ ε 23) F z p ∧
    Cut X (E 0 p) θ (θ*d/2) ε (fun _ => True) ∧
    let v := E 1 (E 0 p + θ • X)
    Across L v θ (θ*d/2) ε (fun _ => True) ∧
    ExitWith b G Y θ ε (θ*d/4/8) E 3 (E 2 (v + θ • L.sum)) y

theorem Cut.forget (h : Cut X z θ γ ε P) : Cut X z θ γ ε (fun _ => True) :=
  ⟨h.1,fun _ _ => trivial⟩

theorem Cut.end_pos (h : Cut X z θ γ ε P) (hy : dist y (z + θ • X) ≤ ε) : γ < y.2 := by
  have h' := h.1 1 (right_mem_Icc.mpr zero_le_one)
  rw [one_smul] at h'
  exact (h' _ hy).1

theorem ExitWith.weak {E : ℕ → Pt → Pt} {n : ℕ}
    (h : ExitWith b F X θ ε γ E n z y) (he : Errors ε E) : Exit b F X θ ε z y := by
  obtain ⟨q,hq,hc,rfl⟩ := h
  exact ⟨q,_,route_enlarge hq (subset_univ _),he n q,he _ _,by linarith [hc.end_pos (he (n+1) _)]⟩

theorem SurvivesWith.weak {E : ℕ → Pt → Pt} {d : ℝ}
    (h : SurvivesWith b F G X L Y θ ε γ d E z y) (he : Errors ε E) (ht : 0 < θ) (hd : 0 < d) :
    Survives b F G X L Y θ ε z y := by
  obtain ⟨p,hp,hc,_,h'⟩ := h
  exact ⟨_,_,⟨p,_,route_enlarge hp (subset_univ _),he 0 p,he 1 _,
    (show 0 < θ*d/2 by positivity).le.trans (hc.end_pos (he 1 _)).le⟩,
    he 2 _,h'.weak he⟩

theorem robust_exit {E : ℕ → Pt → Pt} (he : Errors ε E) (n : ℕ)
    (h : Robust b G x γ ε (fun t => Cut Y t θ (1/2) ε P)) :
    ∃ y, ExitWith b G Y θ ε γ E n x y ∧ P y := by
  obtain ⟨q,hq,hc⟩ := h
  have hc' := hc _ (he n q)
  exact ⟨_,⟨q,hq,hc'.forget,rfl⟩,hc'.2 _ (he (n+1) _)⟩

end SingleControl.PacketCut
