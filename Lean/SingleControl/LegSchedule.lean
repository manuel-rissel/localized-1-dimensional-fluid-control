module
public import SingleControl.LegReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One schedule for a whole bounded set of incoming data -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff
open SingleControl.Reset

variable {Ω Γ I K K' : Set Plane} {u v : Plane → ℝ}
  {Y : Extension.Flow K u} {Z : Extension.Flow K' v}
  {a b c δ σ T M M' N d R ν q θ ι β : ℝ} {P : Set (Drive Ω T)}
  {x y z : Scalar Ω}

variable {G J : RunLeg Ω} {n : ℕ} {F : ℝ → H Ω}


def Played (G J : RunLeg Ω) (F : ℝ → H Ω) (a : ℝ) (x : Scalar Ω) :
    List (ℝ × ℝ) → Scalar Ω → Prop
  | [], z => z = x
  | (δ,ε) :: ds, z => ∃ y w, G a δ F x y ∧ J (a+δ) ε F y w ∧
      Played G J F (a+δ+ε) w ds z

def Ends (a : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => a
  | (δ,ε) :: ds => Ends (a+δ+ε) ds

def Valid (ds : List (ℝ × ℝ)) := ∀ p ∈ ds, 0 < p.1 ∧ 0 < p.2

theorem Valid.bounds {ds : List (ℝ × ℝ)} (h : Valid ds) (a : ℝ) :
    a ≤ Ends a ds := by
  induction ds generalizing a with
  | nil => exact le_rfl
  | cons p ds ih =>
    obtain ⟨δ,ε⟩ := p
    obtain ⟨hd,he⟩ := h (δ,ε) List.mem_cons_self
    exact le_trans (show a ≤ a+δ+ε by dsimp at hd he; linarith)
      (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) _)

theorem Chain.prepend (h : Chain Ω I Y Z R d σ q y M' n z N)
    (h₀ : FollowsCycle Ω I Y Z R d σ q x y M M') :
    Chain Ω I Y Z R d σ q x M (n+1) z N := by
  induction h with
  | start => exact .append .start h₀
  | append _ hh ih => exact .append ih hh

theorem schedule (dom : Domain Ω Γ) (hp : IsCompact P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hg : Ready G I R d (posPath Y Z σ) q)
    (hj : ReturnReady J I R d (negPath Y σ) q)
    (n : ℕ) (hM : 0 ≤ M) (N : ℝ) :
    ∃ ds : List (ℝ × ℝ), ds.length = n ∧ Valid ds ∧ Ends a ds < b ∧
      ∃ M', M ≤ M' ∧ ∀ F ∈ P, ∀ x : Scalar Ω, ‖x‖ ≤ N →
      (∃ z, Played G J (⇑F) a x ds z) ∧
      ∀ z, Played G J (⇑F) a x ds z → Chain Ω I Y Z R d σ q x M n z M' := by
  induction n generalizing a M N with
  | zero =>
    refine ⟨[],rfl,by simp [Valid],hab,M,le_rfl,?_⟩
    intro F _ x _
    exact ⟨⟨x,rfl⟩,fun z h => (show z = x from h).symm ▸ Chain.start⟩
  | succ n ih =>
    obtain ⟨δ,M₁,h₁⟩ := (hg hp ha hab hb M hM N).exists
    obtain ⟨hd,hb₁,hm₁,hu⟩ := h₁
    have ha' := add_nonneg ha hd.le
    have hp' := hM.trans hm₁
    let N₁ := N + q + M₁ * mass dom.bounded
    obtain ⟨ε,h₂⟩ := (hj hp ha' hb₁ hb M₁ hp' N₁).exists
    obtain ⟨he,hb₂,_,hv⟩ := h₂
    let N₂ := N₁ + q + M₁ * mass dom.bounded
    obtain ⟨ds,hl,hval,hend,M',hm',hs⟩ := ih (add_nonneg ha' he.le) hb₂ hp' N₂
    refine ⟨(δ,ε)::ds,by simp [hl],?_,hend,M',hm₁.trans hm',?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl|hp
      · exact ⟨hd,he⟩
      · exact hval p hp
    intro F hf x hx
    obtain ⟨⟨y,hy⟩,hy'⟩ := hu F hf x hx
    have h₁ (w) (hw : G a δ (⇑F) x w) : ‖w‖ ≤ N₁ :=
      ((hy' w hw).bound dom.bounded hM).trans (add_le_add (add_le_add hx le_rfl) le_rfl)
    have h₂ (w z) (hw : G a δ (⇑F) x w) (hz : J (a+δ) ε (⇑F) w z) : ‖z‖ ≤ N₂ :=
      (((hv F hf w (h₁ w hw)).2 z hz).bound dom.bounded hp').trans
        (add_le_add (add_le_add (h₁ w hw) le_rfl) le_rfl)
    obtain ⟨w,hw⟩ := (hv F hf y (h₁ y hy)).1
    obtain ⟨z,hz⟩ := (hs F hf w (h₂ y w hy hw)).1
    refine ⟨⟨z,y,w,hy,hw,hz⟩,?_⟩
    rintro z ⟨y,w,hy,hw,hz⟩
    exact ((hs F hf w (h₂ y w hy hw)).2 z hz).prepend
      ⟨hm₁,y,hy' y hy,(hv F hf y (h₁ y hy)).2 w hw⟩

end SingleControl.Reversal
