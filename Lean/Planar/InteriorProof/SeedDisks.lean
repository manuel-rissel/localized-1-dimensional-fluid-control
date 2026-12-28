module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.InteriorProof.PropConvection
public import Planar.Centres

/-! # Two successive applications of translation generation for the explicit profile -/

@[expose] public noncomputable section
namespace Planar.Interior.Shifts
open Set Filter Metric LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology ContDiff

def disk (z : Plane) (r : ℝ) := {x | Profile.sq (x-z) < r^2}

def move (f : Plane → ℝ) (z x : Plane) := f (x-z)

theorem move_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (z : Plane) :
    ContDiff ℝ ∞ (move f z) :=
  hf.comp (contDiff_id.sub contDiff_const)

theorem move_compact {f : Plane → ℝ} (hf : HasCompactSupport f) (z : Plane) :
    HasCompactSupport (move f z) :=
  hf.comp_homeomorph (Homeomorph.subRight z)

theorem bracket_symm (f g : Plane → ℝ) : Moments.bracket f g = Moments.bracket g f := by
  funext x
  unfold Moments.bracket
  ring

theorem bracket_disjoint {f g : Plane → ℝ} (hd : Disjoint (tsupport f) (tsupport g)) :
    Moments.bracket f g = 0 := by
  funext x
  by_cases h : x ∈ tsupport f
  · have hg := notMem_tsupport_iff_eventuallyEq.mp (Set.disjoint_left.mp hd h)
    rw [bracket_symm,Moments.bracket_congr hg EventuallyEq.rfl,Moments.bracket_zero_left]
    rfl
  · rw [Moments.bracket_congr (notMem_tsupport_iff_eventuallyEq.mp h) EventuallyEq.rfl,
      Moments.bracket_zero_left]
    rfl

/-- Euclidean distance expressed in the product coordinates of the chart. -/
theorem sq_dist (x z : Plane) : Profile.sq (x-z) =
    dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm z) ^ 2 := by
  rw [dist_eq_norm,← map_sub,Complex.sq_norm,Complex.normSq_apply]
  simp only [Profile.sq,pow_two]
  rfl

theorem disk_eq (z : Plane) (r : ℝ) : disk z r =
    Complex.equivRealProdCLM.symm ⁻¹' ball (Complex.equivRealProdCLM.symm z) |r| := by
  ext x
  simp only [disk,mem_ofPred_eq,mem_preimage,mem_ball,sq_dist]
  rw [← sq_lt_sq₀ dist_nonneg (abs_nonneg r),sq_abs]

theorem disk_open (z : Plane) (r : ℝ) : IsOpen (disk z r) := by
  rw [disk_eq]
  exact isOpen_ball.preimage Complex.equivRealProdCLM.symm.continuous

theorem disk_preconnected (z : Plane) (r : ℝ) : IsPreconnected (disk z r) := by
  rw [disk_eq]
  exact ((convex_ball _ _).linear_preimage Complex.equivRealProdCLM.symm.toLinearMap).isPreconnected

theorem disk_nonempty (z : Plane) {r : ℝ} (hr : 0 < r) : (disk z r).Nonempty := by
  rw [disk_eq,abs_of_pos hr]
  exact ⟨z,mem_ball_self hr⟩

theorem mem_disk {x z : Plane} {r : ℝ} (hr : 0 < r) : x ∈ disk z r ↔
    dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm z) < r := by
  rw [disk_eq,abs_of_pos hr]
  exact mem_ball

variable {k : Plane → ℝ} {r : ℝ}

theorem move_radius (hr : 0 < r) (hk : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2)
    {u x : Plane} (hx : x ∈ tsupport (move k u)) :
    dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm u) ≤ r := by
  have hs : x-u ∈ tsupport k := tsupport_comp_subset_preimage k
    (continuous_id.sub continuous_const) hx
  exact (sq_le_sq₀ dist_nonneg hr.le).mp ((sq_dist x u) ▸ hk _ hs)

theorem compact_of_radius (hr : 0 < r) (hk : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2) :
    HasCompactSupport k := by
  let e := Complex.equivRealProdCLM
  apply (isCompact_closedBall (e.symm 0) r |>.image e.continuous).of_isClosed_subset
    (isClosed_tsupport _)
  intro x hx
  refine ⟨e.symm x,mem_closedBall.mpr ?_,e.apply_symm_apply _⟩
  apply (sq_le_sq₀ dist_nonneg hr.le).mp
  rw [← sq_dist,sub_zero]
  exact hk _ hx

/-- A centre outside the intermediate disk cannot interact with a test
inside the smallest disk. A translate centred in the intermediate disk
can only interact with translates centred in the largest disk. -/
theorem nested_disks {k : Plane → ℝ} {z : Plane} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hk : ∀ x ∈ tsupport k, Profile.sq x ≤ r^2) (hks : ContDiff ℝ ∞ k)
    {P : (Plane → ℝ) → Prop} (hP : P 0)
    (hp : ∀ u ∈ disk z (3*ρ), ∀ v ∈ disk z (3*ρ), P (Moments.bracket (move k u) (move k v)))
    (hgen : ∀ g : Plane → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ v, P (Moments.bracket g (move k v))) →
      ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → P (Moments.bracket g f)) :
    ∀ f g : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk z (ρ-r) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ disk z (ρ-r) →
      P (Moments.bracket f g) := by
  intro f g hf hfc hfs hg hgc _
  have hρ := hr.trans hrρ
  have h₃ : 0 < 3*ρ := by positivity
  let e := Complex.equivRealProdCLM.symm
  refine hgen f hf hfc ?_ g hg hgc
  intro u
  by_cases hu : u ∈ disk z ρ
  · have hu' := (mem_disk hρ).mp hu
    rw [bracket_symm]
    refine hgen _ (move_smooth hks u) (move_compact (compact_of_radius hr hk) u) ?_ f hf hfc
    intro v
    by_cases hv : v ∈ disk z (3*ρ)
    · exact hp u ((mem_disk h₃).mpr (by linarith)) v hv
    · suffices Disjoint (tsupport (move k u)) (tsupport (move k v)) by
        rwa [bracket_disjoint this]
      apply Set.disjoint_left.mpr
      intro x hxu hxv
      apply hv
      rw [mem_disk h₃]
      have huv := move_radius hr hk hxu
      have hvx := move_radius hr hk hxv
      rw [dist_comm] at hvx
      exact (dist_triangle (e v) (e x) (e z)).trans_lt (by
        have hxz := dist_triangle (e x) (e u) (e z)
        dsimp [e] at hxz ⊢
        linarith)
  · suffices Disjoint (tsupport f) (tsupport (move k u)) by
      rwa [bracket_disjoint this]
    apply Set.disjoint_left.mpr
    intro x hxf hxu
    apply hu
    rw [mem_disk hρ]
    have hx := (mem_disk (sub_pos.mpr hrρ)).mp (hfs hxf)
    have hux := move_radius hr hk hxu
    rw [dist_comm] at hux
    exact (dist_triangle (e u) (e x) (e z)).trans_lt (by dsimp [e]; linarith)

end Planar.Interior.Shifts
