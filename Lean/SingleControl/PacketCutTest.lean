module
public import SingleControl.PacketCutPair
public import SingleControl.PacketCutSepProbe
import Mathlib.Tactic.Linarith

/-! # Position errors and the two tests at a cut

Errors at the end of a word or a translation are allowed to change
the starting position of the following motion. Every intermediate
position in the indicated tube is tested as well.
-/
@[expose] public noncomputable section
namespace SingleControl.PacketCut
open Set WavePacket WavePacket.Word

variable {U K : Set ℝ} {J : Type} {w : J → ℝ → ℝ}
  {W : List (Leg U)} {b x y z X : Pt} {κ ε θ m a M d r : ℝ}

def Safe (z : Pt) (γ ε D : ℝ) : Set Pt :=
  {p | ∀ q : Pt, dist q p ≤ ε → γ < q.2 ∧ dist q z ≤ D}

def Robust (b : Pt) (W : List (Leg U)) (z : Pt) (γ ε : ℝ) (P : Pt → Prop) : Prop :=
  ∃ y, Route b (Safe z γ ε 23) W z y ∧ ∀ q, dist q y ≤ ε → P q

theorem Passage.robust {P Q : Pt → Prop} (h : Passage b W z κ P) (he : ε < κ/8)
    (he' : ε < 1) (hf : ∀ y, P y → ∀ q, dist q y ≤ ε → Q q) :
    Robust b W z (κ/8) ε Q := by
  obtain ⟨y,hy,hP⟩ := h
  refine ⟨y,route_enlarge hy ?_,hf _ hP⟩
  rintro p ⟨hp,hp'⟩ q hq
  exact ⟨by linarith [(abs_le.mp (coords hq).2).1],
    (dist_triangle q p z).trans (by linarith)⟩

/-- All partial translations in a specified order, including a free
endpoint error. The dimensionless list is multiplied by θ. -/
def Across (L : List Pt) (z : Pt) (θ γ ε : ℝ) (P : Pt → Prop) : Prop :=
  (∀ v, Partial L v → z + θ • v ∈ Safe z γ ε 2) ∧
  ∀ y, dist y (z + θ • L.sum) ≤ ε → P y

def Cut (X z : Pt) (θ γ ε : ℝ) (P : Pt → Prop) : Prop :=
  (∀ s ∈ Icc (0:ℝ) 1, z + θ • (s • X) ∈ Safe z γ ε 2) ∧
  ∀ y, dist y (z + θ • X) ≤ ε → P y

/-- Survival even to the endpoint would require a negative depth. -/
def Lost (X z : Pt) (θ ε : ℝ) : Prop :=
  ∀ y, dist y (z + θ • X) ≤ ε → y.2 < 0

theorem outward (ht : 0 < θ) (ha : 0 < a) (hx : X.2 ≤ -m)
    (hz : z.2 + ε < a*θ*m) : Lost (a • X) z θ ε := by
  intro y hy
  have h := (abs_le.mp (coords hy).2).2
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul] at h
  linarith only [h,hz,mul_le_mul_of_nonneg_left hx (mul_pos ha ht).le]

theorem shift_dist (ht : 0 < θ) {v : Pt} (h : dist y (z + θ • v) ≤ ε) :
    dist y z ≤ ε + θ*‖v‖ := by
  have hh := dist_triangle y (z + θ • v) z
  rw [dist_eq_norm (z + _),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hh
  exact hh.trans (add_le_add h le_rfl)

theorem shift_safe (ht : 0 < θ) {v : Pt} {γ D : ℝ} (hv : ‖v‖ ≤ M)
    (hz : γ + (ε + θ*M) < z.2) (hb : ε + θ*M ≤ D) :
    z + θ • v ∈ Safe z γ ε D := by
  intro y hy
  have h := (shift_dist ht hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv ht.le))
  exact ⟨by linarith [(abs_le.mp (coords h).2).1],h.trans hb⟩

theorem partial_cut (ht : 0 < θ) {γ : ℝ} (hx : ‖X‖ ≤ M)
    (hz : γ + (ε + θ*M) < z.2) (hb : ε + θ*M ≤ 2) :
    ∀ s ∈ Icc (0:ℝ) 1, z + θ • (s • X) ∈ Safe z γ ε 2 := by
  intro s hs
  apply shift_safe ht _ hz hb
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hx

theorem finish (ht : 0 < θ) (hl : θ*d < 1/4) (hm : θ*M < 1/4)
    (he : ε < θ*d/64) (hx : ‖X‖ ≤ M)
    (hz : |z.2 - 1| ≤ θ*d/4) :
    Cut X z θ (1/2) ε (fun p => |p.2-1| ≤ θ*(M+d)) := by
  have hp := abs_le.mp hz
  refine ⟨partial_cut ht hx (by linarith [hp.1]) (by linarith),?_⟩
  intro p h
  have hq := abs_le.mp (coords ((shift_dist ht h).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hx ht.le)))).2
  rw [abs_le]
  constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]

/-- The probe budget is compared to the depth of the inactive
strip. No separation radius occurs in this implication. -/
theorem probe_backward {L : List Pt} (ht : 0 < θ) (hd : 0 < d) (hl : θ*d < 1/4)
    (he : ε < θ*d/256) (hp : ∀ v, Partial (undo L) v → ‖v‖ < d/128)
    (hf : Full K w (θ*d/4) (inverse W)) (i : J) {t : ℝ} (hk : t ∈ K) (hz : θ*d/4 ≤ z.2) :
    Robust (w i t,t) (inverse W) z (θ*d/4/8) ε
      (fun y => Across (undo L) y θ (θ*d/64) ε (fun q => θ*d/64 < q.2)) := by
  obtain ⟨q,hq,_⟩ := hf i t hk z hz
  have hn := mul_pos ht hd
  have hb := (route_end hq).1
  refine Passage.robust (P := fun y => θ*d/4/4 < y.2)
    ⟨q,hq,hb⟩ (by linarith) (by linarith) ?_
  intro y hy p hp'
  have hp₀ := (abs_le.mp (coords hp').2).1
  have hsafe : ∀ v, Partial (undo L) v → p + θ • v ∈ Safe p (θ*d/64) ε 2 :=
    fun v hv => shift_safe ht (hp v hv).le (by linarith) (by linarith)
  exact ⟨hsafe,fun q h => (hsafe _ (Or.inl rfl) q h).1⟩

end SingleControl.PacketCut
