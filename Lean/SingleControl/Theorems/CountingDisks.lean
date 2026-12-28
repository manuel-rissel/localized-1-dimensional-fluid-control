module

public import SingleControl.Theorems.CountingFields
public import Planar.InteriorProof.PropSeed
public import Planar.InteriorProof.Anchor
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Disjoint chart disks and steady translates of one radial stream -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open Planar.Interior Shifts TwoDisk WallEvolution
open scoped Topology Function ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm

/-- It suffices to rule out a finite list with one more point than the bound. -/
theorem count {α : Type} {bad : Set α} {n : ℕ}
    (h : ∀ {ι : Type} [Fintype ι], Fintype.card ι = n + 1 →
      ∀ p : ι → α, Function.Injective p → (∀ i, p i ∈ bad) → False) :
    bad.Finite ∧ bad.ncard ≤ n := by
  have hh (s : Set α) (hs : s ⊆ bad) (ht : s.Finite) (hc : s.ncard = n + 1) : False := by
    let := ht.fintype
    exact h ((Set.fintypeCard_eq_ncard s).trans hc) Subtype.val Subtype.val_injective
      (fun i => hs i.property)
  rcases bad.finite_or_infinite with hf|hi
  · refine ⟨hf,?_⟩
    by_contra! hn
    obtain ⟨s,hs,hc⟩ := Set.exists_subset_card_eq (Nat.succ_le_of_lt hn)
    exact hh s hs (hf.subset hs) hc
  obtain ⟨s,hs,ht,hc⟩ := hi.exists_subset_ncard_eq (n+1)
  exact (hh s hs ht hc).elim

/-- A common radius works because the list of points is finite.
The restriction below one also gives injective small chart disks on the torus. -/
theorem disks {ι : Type*} [Fintype ι] {O : Set Plane} (ho : IsOpen O)
    {p : ι → Plane} (hp : Function.Injective p) (hi : ∀ i, p i ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ 8*ρ < 1 ∧ (∀ i, disk (p i) (4*ρ) ⊆ O) ∧
      Pairwise (Disjoint on fun i => disk (p i) (4*ρ)) := by
  have h₁ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, disk (p i) (4*ρ) ⊆ O := by
    apply eventually_all.mpr
    intro i
    have hO := ho.preimage Complex.equivRealProdCLM.continuous
    have hmem : euc (p i) ∈ Complex.equivRealProdCLM ⁻¹' O := by simpa using hi i
    obtain ⟨d,hd,hb⟩ := isOpen_iff.mp hO _ hmem
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : (0:ℝ) < d/4))] with ρ hr hr'
    change 0 < ρ at hr
    change ρ < d/4 at hr'
    intro x hx
    have he : euc x ∈ ball (euc (p i)) d :=
      ((mem_disk (by linarith : 0 < 4*ρ)).mp hx).trans (by linarith)
    simpa using hb he
  have h₂ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 8*ρ < dist (euc (p i)) (euc (p j)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hd := dist_pos.mpr (Complex.equivRealProdCLM.symm.injective.ne (hp.ne h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (div_pos hd (by norm_num : (0:ℝ) < 8)))] with ρ hρ
    exact fun _ => by linarith [show ρ < dist (euc (p i)) (euc (p j))/8 from hρ]
  have h₀ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Ioo (0:ℝ) (1/8) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ρ,⟨hr,hr'⟩,hD,hd⟩ := (h₀.and (h₁.and h₂)).exists
  refine ⟨ρ,hr,by linarith,hD,?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h₄ : 0 < 4*ρ := by linarith
  have h := (mem_disk h₄).mp hx
  rw [dist_comm] at h
  linarith [(mem_disk h₄).mp hy,hd i j hij,dist_triangle (euc (p i)) (euc x) (euc (p j))]

/-- The radial stream used at both inputs of the mixed-translates lemma. -/
theorem radial {ρ : ℝ} (hρ : 0 < ρ) :
    let ψ := Seed.stream (ρ/4)
    ContDiff ℝ ∞ ψ ∧ ψ ≠ 0 ∧ tsupport ψ ⊆ disk 0 (ρ/2) ∧
    ∀ y, Steady (Extension.field (move ψ y)) := by
  have h : 0 < ρ/4 := by linarith
  refine ⟨Seed.stream_smooth _,?_,?_,?_⟩
  · intro he
    exact (Seed.stream_neg h).ne (congrFun he 0)
  · intro x hx
    change Planar.Profile.sq (x-0) < (ρ/2)^2
    rw [sub_zero]
    exact (Seed.stream_support hx).trans_lt (sq_lt_sq₀ h.le (by linarith) |>.mpr (by linarith))
  intro y
  funext x
  rw [conv,field_curl]
  exact congrFun (steady_move (u := y) (Seed.stream_smooth _) (Seed.self_zero _)) x

end SingleControl.Counting
