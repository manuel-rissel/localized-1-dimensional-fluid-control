module

public import SingleControl.CollarTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite lists of physical probes in either time order
-/

@[expose] public noncomputable section
namespace SingleControl.CollarWave
open Set Filter Topology
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Pulse.Cartesian
open scoped ContDiff

set_option maxHeartbeats 700000

open WavePacket WavePacket.Word SingleControl.Cone.Rough Planar.ArcControl

variable {L R δ h d θ t s u : ℝ} {Ω Γ E : Set Plane} {f : Frame L} {U K : Set ℝ}
  {c : Arcs Ω Γ} {p : Densities c} {B : Inlet.Band p t}

variable {X : Plane → Plane} {A C M N ε r : ℝ} {x₀ x y : Plane} {w : Wall L U}
  {z : Scale L} {dom : Domain Ω Γ} {I : Set ℝ} {F : Finset (Separate.Probe I)}
  {Y : H Ω} {i : Inlet.Fibre p t}

open SingleControl.Separate
abbrev Coeff (I : Set ℝ) := List (Probe I × ℝ)
variable {D G : Set Plane} {b : Coeff I} {T : ℝ}

def times (h : ℝ) (b : Coeff I) : Coeff I := b.map fun m => (m.1,m.2*h)

def probeFlow (dom : Domain Ω Γ) (p : Densities c) (k : Probe I) :=
  Switched.generator (Signed.motion dom p k) le_rfl

def walk (dom : Domain Ω Γ) (p : Densities c) (h : ℝ) (b : Coeff I) :=
  Signed.walk dom p (times h b)

def traces (dom : Domain Ω Γ) (p : Densities c) (h : ℝ) (D : Set Plane) :
    Coeff I → Plane → Prop
  | [], x => x ∈ D
  | (k,r) :: b, x =>
      (∀ s ∈ Icc (0:ℝ) 1, shortPath (probeFlow dom p k) r h x s ∈ D) ∧
      traces dom p h D b ((Signed.motion dom p k).Φ (r*h) x)

def travel (dom : Domain Ω Γ) (p : Densities c) (b : Coeff I) : ℝ :=
  (b.map fun m => |m.2| * (Signed.motion dom p m.1).bounded.choose).sum

theorem travel_nonneg (dom : Domain Ω Γ) (p : Densities c) (b : Coeff I) :
    0 ≤ travel dom p b := by
  induction b with
  | nil => exact le_rfl
  | cons e b ih =>
    simp only [travel,List.map_cons,List.sum_cons]
    exact add_nonneg (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans
      ((Signed.motion dom p e.1).bounded.choose_spec 0))) ih

theorem traces_mono (he : traces dom p h D b x) (hs : D ⊆ G) :
    traces dom p h G b x := by
  induction b generalizing x with
  | nil => exact hs he
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ⟨fun s ht => hs (he.1 s ht),ih he.2⟩

theorem traces_end (he : traces dom p h D b x) : walk dom p h b x ∈ D := by
  induction b generalizing x with
  | nil => exact he
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ih he.2

theorem traces_inter (he : traces dom p h D b x) (hf : traces dom p h G b x) :
    traces dom p h (D ∩ G) b x := by
  induction b generalizing x with
  | nil => exact ⟨he,hf⟩
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    exact ⟨fun s ht => ⟨he.1 s ht,hf.1 s ht⟩,ih he.2 hf.2⟩

theorem traces_distance (dom : Domain Ω Γ) (p : Densities c) (b : Coeff I)
    (hh : 0 < h) (x : Plane) :
    traces dom p h {y | dist y x ≤ travel dom p b*h} b x := by
  induction b generalizing x with
  | nil => simp [traces,travel]
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    have hd {s} (hs : s ∈ Icc (0:ℝ) 1) := short_dist (probeFlow dom p k) r hh x hs
    have he := hd (right_mem_Icc.mpr zero_le_one)
    rw [short_end] at he
    have hle := mul_nonneg (travel_nonneg dom p b) hh.le
    rw [traces]
    refine ⟨fun s hs => (hd hs).trans ?_,traces_mono (ih _) ?_⟩
    · simp only [travel,List.map_cons,List.sum_cons,add_mul]
      exact le_add_of_nonneg_right hle
    intro y hy
    simp only [Set.mem_ofPred_eq,travel,List.map_cons,List.sum_cons,add_mul]
    rw [add_comm]
    exact (dist_triangle _ _ _).trans (add_le_add hy he)

theorem traces_clear (ht : ∀ m ∈ b, 0 < m.2) (hh : 0 < h)
    (he : ∀ x ∈ D, traces dom p h (Reversal.inlet c)ᶜ b x) :
    Signed.path_clear dom p D (times h b) := by
  induction b generalizing D with
  | nil => trivial
  | cons e b ih =>
    rcases e with ⟨k,r⟩
    have hr : 0 < r*h := mul_pos (ht (k,r) List.mem_cons_self) hh
    refine ⟨?_,ih (fun m hm => ht m (List.mem_cons_of_mem _ hm)) ?_⟩
    · intro x hx s hs
      have h₀ := (he x hx).1 (s/(r*h))
        ⟨div_nonneg hs.1 hr.le,(div_le_one hr).mpr hs.2⟩
      rw [shortPath,mul_div_cancel₀ _ hr.ne'] at h₀
      exact h₀
    rintro y ⟨x,hx,rfl⟩
    exact (he x hx).2

end SingleControl.CollarWave
