module

public import Boundary.Characteristics

/-!
# A uniform inlet collar for a compactly supported test

Write a and b for the derivatives of the signed depth along the two fields.
At a wall point in the support of the test, the numbers a, b − a and 2a − b
are all positive. The maximum of the depth and the minimum of these three
numbers is thus positive throughout the closed fluid region in the support.
Its uniform lower bound gives both the inlet speed and the collar width.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Characteristics
open Set Spatial

theorem active_collar {Ω Γ : Set Plane} {c : Chart Ω Γ} {X Y : Plane → Plane}
    {p : ℝ × Plane → ℝ} {depth : Plane → ℝ}
    (ho : IsOpen Ω) (hpc : HasCompactSupport p) (hd : Continuous depth)
    (region : ∀ z, z ∈ Ω ↔ 0 < depth z)
    (hX : Continuous (along depth X)) (hY : Continuous (along depth Y))
    (normal : ∀ y ∈ Ioc (1:ℝ) 2, along depth X (c.ξ y) = inlet c y ∧
      along depth Y (c.ξ y) = GatePair.ratio y * inlet c y)
    (support : ∀ t, ∀ z ∈ frontier Ω, (t,z) ∈ tsupport p → z ∈ c.ξ '' Ioo 1 2) :
    ∃ m : ℝ, 0 < m ∧
      (∀ t, ∀ y ∈ Ioc (1:ℝ) 2, p (t,c.ξ y) ≠ 0 → m ≤ inlet c y) ∧
      (∀ t, ∀ z ∈ Ω, p (t,z) ≠ 0 → depth z < m →
        m ≤ along depth X z ∧ ∃ y ∈ Icc (1:ℝ) 2, along depth Y z = y * along depth X z) := by
  let a := along depth X
  let b := along depth Y
  let g := fun z => max (depth z) (min (a z) (min (b z - a z) (2 * a z - b z)))
  let K := Prod.snd '' tsupport p ∩ closure Ω
  have hc : IsCompact K := (hpc.isCompact.image continuous_snd).inter_right isClosed_closure
  have hg : Continuous g :=
    hd.max (hX.min ((hY.sub hX).min ((continuous_const.mul hX).sub hY)))
  have hpos : ∀ z ∈ K, 0 < g z := by
    rintro z ⟨⟨⟨t,z'⟩,hp,rfl⟩,hz⟩
    by_cases hi : z' ∈ Ω
    · exact lt_max_of_lt_left ((region z').mp hi)
    have hf : z' ∈ frontier Ω := ⟨hz,fun h => hi (interior_subset h)⟩
    obtain ⟨y,hy,he⟩ := support t z' hf hp
    have hn := normal y ⟨hy.1,hy.2.le⟩
    have hv := inlet_pos c y hy
    apply lt_max_of_lt_right
    change 0 < min (along depth X z') (min (along depth Y z' - along depth X z')
      (2 * along depth X z' - along depth Y z'))
    rw [← he,hn.1,hn.2]
    exact lt_min hv (lt_min (sub_pos.mpr (lt_mul_of_one_lt_left hv (GatePair.ratio_mem _ hy).1))
      (sub_pos.mpr (mul_lt_mul_of_pos_right (GatePair.ratio_mem _ hy).2 hv)))
  obtain ⟨m,hm,hl⟩ := hc.exists_forall_le' hg.continuousOn hpos
  have near (t : ℝ) (z : Plane) (hz : z ∈ closure Ω) (hp : p (t,z) ≠ 0)
      (hs : depth z < m) : m ≤ a z ∧ m ≤ b z - a z ∧ m ≤ 2 * a z - b z := by
    have hh := hl z ⟨⟨(t,z),subset_tsupport p hp,rfl⟩,hz⟩
    exact (le_min_iff.mp ((le_max_iff.mp hh).resolve_left hs.not_ge)).imp_right le_min_iff.mp
  refine ⟨m,hm,?_,?_⟩
  · intro t y hy hp
    have hw := c.wall (c.image (show y ∈ Ioo (0:ℝ) 5 from
      ⟨lt_trans (by norm_num) hy.1,hy.2.trans_lt (by norm_num)⟩))
    have hs : depth (c.ξ y) ≤ 0 :=
      le_of_not_gt fun h => hw.2 (ho.interior_eq.symm ▸ (region _).mpr h)
    rw [← (normal y hy).1]
    exact (near t _ hw.1 hp (hs.trans_lt hm)).1
  · intro t z hz hp hs
    obtain ⟨ha,hlow,hhigh⟩ := near t z (subset_closure hz) hp hs
    have h : 0 < a z := hm.trans_le ha
    refine ⟨ha,b z / a z,⟨(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_⟩,
      (div_mul_cancel₀ _ h.ne').symm⟩
    · linarith
    · linarith

end LocalizedBoundary.Characteristics
