module
public import SingleControl.InteriorBridgeCross

/-! # Producing interactions on a dense set of centres for one common scale -/

@[expose] public noncomputable section
namespace SingleControl.InteriorBridge.Scales
open Set Filter Metric MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial Planar.Interior Shifts TwoDisk
open scoped Topology ContDiff
local notation "euc" => Complex.equivRealProdCLM.symm
local notation "Field" => Plane → Plane

variable {O : Set Plane} {E : Submodule ℝ (Field)} {A : Annuli}
  {s t : Finset ℕ} {n : ℕ} {p y z : Plane} {ρ : ℝ}

/-- Condition (ii), using the quotient of actual chart fields by the
representatives of the given velocity space. Only tails inside the chart matter. -/
def Many (O : Set Plane) (E : Submodule ℝ (Field)) (A : Annuli) : Prop :=
  ¬IsMeagre {y ∈ O | Tail (E.mkQ ∘ A.field y)}

theorem Many.subsequence (h : Many O E A) {g : ℕ → ℕ} (hg : StrictMono g) :
    Many O E (A.restrict g hg) := by
  intro hbad
  apply h
  apply hbad.mono
  rintro y ⟨hy,ht⟩
  exact ⟨hy,ht.subsequence hg.tendsto_atTop⟩

theorem choose_radius (ha : ∀ i j, i < j → A.R j < A.r i)
    (hO : IsOpen O) (hp : p ∈ O) (s : Finset ℕ) :
    ∃ ρ, Buffer A s ρ ∧ disk p (4*ρ) ⊆ O := by
  have hop := hO.preimage Complex.equivRealProdCLM.continuous
  have hmem : euc p ∈ Complex.equivRealProdCLM ⁻¹' O := by simpa using hp
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hop _ hmem
  have hs : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < d/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hd (by norm_num)))
  obtain ⟨ρ,h,hρ⟩ := ((buffer ha s).and hs).exists
  refine ⟨ρ,h,?_⟩
  intro t ht
  have hh : euc t ∈ ball (euc p) d :=
    ((mem_disk (by linarith [h.pos] : 0 < 4*ρ)).mp ht).trans (by linarith)
  simpa using hb hh

/-- The finite lists need to work only on a dense set. Translating the
same small test to two centres already supplies all mixed interactions. -/
theorem Many.common {P : (Plane → ℝ) → Prop}
    (hO : IsOpen O) (h : Many O E A)
    (hint : ∀ u v, Supported O u → Supported O v → Steady u → u ∈ E → v ∈ E → P (mixed u v)) :
    ∃ (p : Plane) (ρ : ℝ) (f : Plane → ℝ) (U : Set Plane), 0 < ρ ∧ disk p (4*ρ) ⊆ O ∧
      ContDiff ℝ ∞ f ∧ f ≠ 0 ∧ tsupport f ⊆ disk 0 (ρ/2) ∧
      disk p (3*ρ) ⊆ closure U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        P (mixed (Extension.field (move f y)) (Extension.field (move f z))) := by
  obtain ⟨g,hg,hsep⟩ := separated A.small A.pos A.lt
  let B := A.restrict g hg
  have hB : ∀ i j, i < j → B.R j < B.r i := hsep
  obtain ⟨s,t,N,U,hd,⟨p,hp⟩,hu⟩ := twin_span (Z := fun y => E.mkQ ∘ B.field y)
    (h.subsequence hg) (fun y hy => B.fits hO hy)
  obtain ⟨ρ,hbuf,hsub⟩ := choose_radius hB (hO.inter isOpen_interior) hp (s ∪ t)
  have hρ := hbuf.pos
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and
    (B.small.eventually (gt_mem_nhds (half_pos hρ)))).exists
  have hn₁ : B.R n < ρ/2 := hn'
  have hD := hsub.trans inter_subset_left
  refine ⟨p,ρ,B.ψ n,disk p (3*ρ) ∩ U,hρ,hD,B.smooth n,B.nonzero n,
    B.support n hn₁.le,?_,?_⟩
  · intro y hy
    apply (disk_open p _).inter_closure
    exact ⟨hy,interior_subset (hsub (subdisk_same (by positivity : 0 < 3*ρ)
      (by linarith : 3*ρ ≤ 4*ρ) hy)).2⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  exact corrected_pair hint hB hd hbuf hy hz hD (hn₁.trans (half_lt_self hρ))
    (fun i hi => (hu y hy').1 _ (Finset.mem_union_left _ hi))
    (fun i hi => (hu z hz').1 _ (Finset.mem_union_right _ hi))
    ((hu y hy').2 n hn).1 ((hu z hz').2 n hn).2

end SingleControl.InteriorBridge.Scales
