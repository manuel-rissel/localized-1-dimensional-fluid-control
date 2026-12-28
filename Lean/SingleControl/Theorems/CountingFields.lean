module

public import SingleControl.DiskMixed

/-! # Steady fields in disjoint disks and their diagonal mixed interaction -/

@[expose] public noncomputable section
namespace SingleControl.Counting
open Set Filter LocalizedBoundary.Spatial Planar.Interior TwoDisk
open scoped Topology Function
local notation "Field" => Plane → Plane

variable {ι : Type*} {O : Set Plane} {D : ι → Set Plane}
  {u v : ι → (Field)} {w z : Field}

/-- Multiplying the two fields by constants multiplies their mixed curl
by the product, including for negative constants. -/
theorem mixed_scale (a b : ℝ) (w z : Field) :
    mixed (a • w) (b • z) = (a*b) • mixed w z := by
  funext x
  rw [mixed,curl_smul,curl_smul,fderiv_const_smul_field,fderiv_const_smul_field]
  simp only [Pi.smul_apply,smul_apply,map_smul,smul_smul,mixed,smul_add]
  rw [mul_comm a b]

/-- A linear combination of steady fields with disjoint supports stays
steady, with support in the same union of disks. -/
theorem sum_steady [Nonempty ι] (hD : ∀ i, D i ⊆ O) (hd : Pairwise (Disjoint on D))
    (hu : ∀ i, Supported (D i) (u i)) (hs : ∀ i, Steady (u i))
    (a : ι → ℝ) (s : Finset ι) :
    let w := ∑ i ∈ s, a i • u i
    Supported O w ∧ Steady w ∧ ∀ x ∈ tsupport w, ∃ i ∈ s, x ∈ D i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := ((hu i).mono (hD i)).smul 0
    have t := (hs i).smul 0
    rw [zero_smul] at h t
    rw [Finset.sum_empty]
    exact ⟨h,t,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hi' := (hu i).smul (a i)
    rw [Finset.sum_insert hi]
    refine ⟨(hi'.mono (hD i)).add h₁,((hs i).smul _).add h₂ ?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := h₃ x hx'
      exact Set.disjoint_left.mp (hd (show i ≠ j by rintro rfl; exact hi hj)) (hi'.inside hx) hxj
    intro x hx
    rcases tsupport_add _ _ hx with h|h
    · exact ⟨i,Finset.mem_insert_self _ _,hi'.inside h⟩
    obtain ⟨j,hj,hxj⟩ := h₃ x h
    exact ⟨j,Finset.mem_insert_of_mem hj,hxj⟩

private theorem sum_local [Fintype ι] (hu : ∀ i, Supported (D i) (u i))
    (hd : Pairwise (Disjoint on D)) (a : ι → ℝ)
    {i : ι} {x : Plane} (hx : x ∈ D i) :
    (∑ j, a j • u j) =ᶠ[𝓝 x] a i • u i := by
  classical
  have hh : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → u j y = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases h : j ≠ i
    · have he : x ∉ tsupport (u j) := fun h' => Set.disjoint_left.mp (hd h) ((hu j).inside h') hx
      exact (notMem_tsupport_iff_eventuallyEq.mp he).mono fun _ h' _ => h'
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hh] with y hy
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  rw [Pi.smul_apply,hy j hj,smul_zero]

private theorem mixed_vanish {x : Plane} (h : x ∉ tsupport w) (g : x ∉ tsupport z) :
    mixed w z x = 0 := by
  rw [mixed_congr (notMem_tsupport_iff_eventuallyEq.mp h)
    (notMem_tsupport_iff_eventuallyEq.mp g)]
  simp [mixed]

/-- Near each point a disjoint family has at most one active disk.
The independent sign of the second velocity therefore survives inside
a sum of squares with no off-diagonal terms. -/
theorem diagonal [Fintype ι] [Nonempty ι] (hd : Pairwise (Disjoint on D))
    (hu : ∀ i, Supported (D i) (u i)) (hv : ∀ i, Supported (D i) (v i))
    (hs : ∀ i, Steady (u i)) (ht : ∀ i, Steady (v i)) (a σ : ι → ℝ) :
    mixed (∑ i, a i • u i) (∑ i, (a i * σ i) • v i) =
    ∑ i, (a i^2 * σ i) • mixed (u i) (v i) := by
  classical
  funext x
  have hz (j : ι) (hj : x ∉ D j) : ((a j^2 * σ j) • mixed (u j) (v j)) x = 0 := by
    rw [Pi.smul_apply,mixed_vanish (mt (@(hu j).inside x) hj) (mt (@(hv j).inside x) hj),smul_zero]
  rw [Finset.sum_apply]
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i,hi⟩ := hx
    rw [eq_comm,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [mixed_congr (sum_local hu hd a hi) (sum_local hv hd (fun j => a j * σ j) hi),
        mixed_scale,pow_two,mul_assoc]
    exact fun j _ hj => hz j (Set.disjoint_left.mp (hd hj.symm) hi)
  have hD : ∀ i, D i ⊆ Set.univ := fun _ => subset_univ _
  have h₁ := (sum_steady hD hd hu hs a Finset.univ).2.2
  have h₂ := (sum_steady hD hd hv ht (fun j => a j * σ j) Finset.univ).2.2
  rw [Finset.sum_eq_zero (fun j _ => hz j (fun h => hx ⟨j,h⟩))]
  apply mixed_vanish
  · intro h
    obtain ⟨i,_,hi⟩ := h₁ x h
    exact hx ⟨i,hi⟩
  intro h
  obtain ⟨i,_,hi⟩ := h₂ x h
  exact hx ⟨i,hi⟩

end SingleControl.Counting
