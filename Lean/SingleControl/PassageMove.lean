module
public import SingleControl.SweepFollows
public import SingleControl.FrontBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Keeping the accuracy of one passage independent of earlier amplitude bounds -/
@[expose] public noncomputable section
namespace SingleControl.Reversal
open Set Metric Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open SingleControl.Cone.Transition SingleControl.Bracket
open scoped Topology ContDiff
variable {K K' Ω Γ A : Set Plane} {u v : Plane → ℝ} (Y : Extension.Flow K u)
    (Z : Extension.Flow K' v) {σ R : ℝ}
local notation "μ" => volume.restrict Ω


variable {M N B L q d ν δ b ε η ι : ℝ} {D : Drift Ω}
  {F : ℝ → H Ω} {z : ℝ → Scalar Ω} {G : ℝ → H Ω}
  {V : ℝ → Plane → Vec} {x w : Scalar Ω}
  {E : Set Plane} {f g : Plane → ℝ} {a : Plane → ℝ → Plane}

def Readable (Ω E A : Set Plane) (a : Plane → ℝ → Plane)
    (f g : Plane → ℝ) (M q η : ℝ) : Prop :=
  ∀ y ∈ Ω, y ∈ A →
    |g y| ≤ M ∧ (∀ u ∈ Ω, dist u (a y 0) < q → u ∈ E ∧ |f u - g y| ≤ η) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ frontier Ω, dist u (a y t) < q → |g y| ≤ η

def Moves (Ω A : Set Plane) (a : Plane → ℝ → Plane)
    (x w : Scalar Ω) (B M N q ι : ℝ) : Prop :=
  ∀ E f g ε η, 0 ≤ ε → 0 ≤ η →
    Tracks E x f B M ε → Readable Ω E A a f g M q η →
    Tracks A w g (B+ι) N (ε+η+ι)

theorem Tracks.enlarge {B' M' ε' : ℝ} (h : Tracks E x f B M ε)
    (hB : B ≤ B') (hM : M ≤ M') (he : ε ≤ ε') : Tracks E x f B' M' ε' := by
  obtain ⟨p,hp,hm,hi⟩ := h
  exact ⟨p,hp.trans hB,hm.mono (fun _ hy => hy.trans hM),
    hi.mono (fun _ hy h => (hy h).trans he)⟩

theorem moves_of_path (dom : Domain Ω Γ)
    (hν : 0 < ν) (hδ : 0 < δ) (hb : 0 ≤ b-δ*1) (hf : MemLp F 2 (volume.restrict (Icc 0 b)))
    (hz : WeakDirichlet ν b 1 δ F D z G) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hq : 0 < q) (hr : Room (δ*ν) L q d)
    (hd : 2*M * Real.exp (-d) ≤ ι/2) (hB : Real.sqrt (Cut.tail ν b δ F) ≤ ι)
    (hp : ∀ y ∈ Ω, y ∈ A → a y 1 = y ∧ Curve (a y) V ∧ follows D V (a y) L q)
    (hw : ∀ᵐ y ∂μ, |w y| ≤ N) (ha : ∀ᵐ y ∂μ, y ∈ A → |w y| ≤ ι/2) :
    Moves Ω A a (z 0) (z 1 + w) B M (M+N) q ι := by
  intro E f g ε η hε hη hx h
  have hh : Guides Ω E A f g V D L M q η := by
    intro y hy hA
    obtain ⟨h₀,h₁,h₂⟩ := h y hy hA
    obtain ⟨hy',hc,e,he,he'⟩ := hp y hy hA
    exact ⟨h₀,_,_,hy',hc,he,he',h₁,h₂⟩
  exact (hx.advance dom hν hδ hb hf hz hM hε hη hL hq hr hh hw ha).enlarge
    (add_le_add le_rfl hB) le_rfl (by linarith only [hd])

theorem room_small (ν d L : ℝ) (hq : 0 < q) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Room (δ*ν) L q d := by
  have h : Tendsto (fun δ : ℝ => δ*ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).mul_const ν
  have hw := arcWeight_pos L
  have hh (x y : ℝ) (hy : 0 < y) : ∀ᶠ δ : ℝ in 𝓝[>] 0, x*(δ*ν) < y := by
    exact (h.const_mul x).eventually (gt_mem_nhds (show x*0 < y by simpa using hy))
  filter_upwards [hh 2 ((arcWeight L*q)^2) (by positivity),
    hh d ((3/4)*(arcWeight L*q)^2) (by positivity)] with δ h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

end SingleControl.Reversal
