module

public import SingleControl.AppendixWallArclength

/-!
# Sparse realization in terms of the prescribed shapes

The finite family of nonnegative time weights supplies a common bound
by compactness. The slot widths are positive even for a zero weight.
The profile and the moment of each pulse use exactly the given shape.
-/

@[expose] public noncomputable section
namespace SingleControl.AppendixWall
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped ContDiff Topology
open SingleControl.Pulse SingleControl.Pulse.Cartesian SingleControl.Cone.Rough

variable {A Γ E : Set Plane} {T b L δ R x y : ℝ} {S : Type} [TopologicalSpace S]
  {a : S → ℝ → ℝ} {G : S → ℝ → ℝ → ℝ} {f : Frame L}
  {m : ℕ} {P : Type} [TopologicalSpace P] {χ β : Fin m → ℝ → ℝ}
  {g : P → Fin m → ℝ → ℝ} {π : S → P}

private theorem uniform_weights [CompactSpace P]
    (hg : ∀ j, Continuous (fun z : P × ℝ => g z.1 j z.2))
    (hn : ∀ p j t, 0 ≤ g p j t) (hoff : ∀ p j t, t ∉ Ioc x y → g p j t = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p j t, g p j t ∈ Icc 0 M := by
  have hs : IsCompact ((univ : Set P) ×ˢ Icc x y) := isCompact_univ.prod isCompact_Icc
  choose D hD using fun j => hs.exists_bound_of_continuousOn (hg j).continuousOn
  have hM : 0 ≤ ∑ j, |D j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨_,hM,fun p j t => ⟨hn p j t,?_⟩⟩
  by_cases ht : t ∈ Ioc x y
  · have h₁ : g p j t ≤ D j :=
      (le_abs_self _).trans (hD j (p,t) ⟨mem_univ _,Ioc_subset_Icc_self ht⟩)
    exact (h₁.trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j => |D j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  · rw [hoff p j t ht]
    exact hM

/-- Theorem A.7 with intrinsic arclength data. The construction gives
the precise direction and the physical signal for each member of one
common sequence of schedules, including the compact-family assertion. -/
theorem shape_sparse_energy_arclength [CompactSpace S] [CompactSpace P]
    {Q : ℝ → ℝ} {τ : ℝ}
    (band : CollarWave.Band f (interior A) E δ R) (tube : Tube f A E δ)
    (dom : Domain (interior A) Γ) (hq : ContDiff ℝ ∞ Q) (hp : Function.Periodic Q L)
    (h₀ : (∫ t in (0:ℝ)..L, Q t) = 0)
    (hφ : ∀ j, ContDiff ℝ ∞ (χ j)) (hper : ∀ j, Function.Periodic (χ j) L)
    (hβ : ∀ j, Shape (β j))
    (hg : ∀ j, Continuous (fun z : P × ℝ => g z.1 j z.2))
    (hn : ∀ p j t, 0 ≤ g p j t) (hoff : ∀ p j t, t ∉ Ioc x y → g p j t = 0)
    (hπ : Continuous π) (h : ArclengthBackground L b T a G)
    {u : S → Solenoidal (interior A)} {F₀ : S → Lp (H (interior A)) 2 (time (τ+T))}
    (hu : Continuous u) (hf : Continuous F₀)
    (hτ : 0 < τ) (hx : 0 < x) (hxy : x < y) (hy : y < b) (ht : b < T) :
    ∃ B : Program P m, B.g = g ∧ B.base.shape = β ∧ (∀ j, B.base.A j = 1) ∧
      (∀ Y, f.flux Y = Q → ∀ p j s,
        direction f Y (B.data p) χ j s = χ j s * (hβ j).M (Q s)) ∧
      (∀ p (n : ℕ) (h : ℝ) (hh : 0 < h) (i : Fin n × Fin m) t,
        let e := ListData.ending x h i
        let ρ := h * (g p i.2 e + h)
        ((B.data p).slots x h hh i).signal t = 1/ρ * β i.2 (1 + (t-e)/ρ^2)) ∧
      ∃ (g₀ : S → ℝ → Plane → ℝ) (H₀ : Background (interior A) b T a g₀),
        (∀ k t r, g₀ k t (f.point r) = G k t r) ∧ (∀ k t, G k t = 0 → g₀ k t = 0) ∧
        ∃ (w : S → Scalar (interior A)) (F : S → Lp (H (interior A)) 2 (time T)),
          Continuous w ∧ Continuous F ∧ (∀ k, Reset.Gap 1 τ (F₀ k) (u k) (w k)) ∧
          (∀ k, ⇑(F k) =ᵐ[time T] fun t => F₀ k (τ+t)) ∧ Sparse dom tube Q χ B π H₀ w F x y := by
  obtain ⟨M,hM,hbound⟩ := uniform_weights hg hn hoff
  let B : Program P m := {
    base := {
      shape := β
      valid := hβ
      A := fun _ => 1
      rate := fun _ _ => 0
      G := M
      nonneg := hM
      weights := fun _ _ => ⟨le_rfl,hM⟩ }
    g := g
    bounded := hbound
    joint := fun j t => (hg j).comp (continuous_id.prodMk continuous_const) }
  refine ⟨B,rfl,rfl,fun _ => rfl,?_,fun _ _ _ _ _ _ => rfl,?_⟩
  · intro Y hY p j s
    change 1 * χ j s * (hβ j).M (1 * f.flux Y s) = _
    rw [one_mul,one_mul,hY]
  · exact sparse_energy_arclength (B := B) band tube dom hq hp h₀ hφ hper hg hoff hπ h hu hf
      hτ hx hxy hy ht

end SingleControl.AppendixWall
