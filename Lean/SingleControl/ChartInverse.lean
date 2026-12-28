module
public import SingleControl.Sources
public import Boundary.LocalRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Extending a coordinate representation from a compact set -/
@[expose] public noncomputable section
namespace SingleControl.Chart
open LocalizedBoundary LocalizedBoundary.Spatial Set Filter
open scoped Topology ContDiff Manifold

variable {K : Set Plane} {c : Plane → Plane} {g : Plane → ℝ}

theorem from_image (hc : ContDiff ℝ 2 c) (hK : IsCompact K) (hi : InjOn c K)
    (hr : ∀ x ∈ K, Function.Injective (fderiv ℝ c x))
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x) {x : Plane} (hx : x ∈ K) :
    ∃ h : Plane → ℝ, ContDiffAt ℝ 2 h (c x) ∧
      ∀ᶠ z in 𝓝 (c x), ∀ y ∈ K, c y = z → h z = g y := by
  have hd : Function.Injective (fderiv ℝ c x).toLinearMap := hr x hx
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ c x) (LinearMap.ker_eq_bot.mpr hd)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hd))
  have h : HasFDerivAt c (L : Plane →L[ℝ] Plane) x :=
    (hc.differentiable (by norm_num) x).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hc.contDiffAt.toOpenPartialHomeomorph c h hn
  have hxe : x ∈ e.source := hc.contDiffAt.mem_toOpenPartialHomeomorph_source h hn
  have he : ContDiffAt ℝ 2 e.symm (c x) := hc.contDiffAt.to_localInverse h hn
  have ha : c x ∉ c '' (K \ e.source) := by
    rintro ⟨y,hy,hy'⟩
    exact hy.2 ((hi hy.1 hx hy').symm ▸ hxe)
  refine ⟨g ∘ e.symm,?_,?_⟩
  · exact (hg _ (show e.symm (c x) ∈ K by
      rw [show e.symm (c x) = x from e.left_inv hxe]; exact hx)).comp _ he
  filter_upwards [((hK.diff e.open_source).image hc.continuous).isClosed.isOpen_compl.mem_nhds ha]
    with z hz
  rintro y hy rfl
  have hj : y ∈ e.source := by
    by_contra hm
    exact hz ⟨y,⟨hy,hm⟩,rfl⟩
  exact congrArg g (e.left_inv hj)

theorem extend_coordinates (hc : ContDiff ℝ 2 c) (hK : IsCompact K) (hi : InjOn c K)
    (hr : ∀ x ∈ K, Function.Injective (fderiv ℝ c x))
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x)
    (hz : ∀ x ∈ K, x ∈ tsupport g → 0 < (c x).2) :
    ∃ f : Plane → ℝ, ContDiff ℝ 2 f ∧ (∀ x, f (x,0) = 0) ∧ EqOn (f ∘ c) g K := by
  let t := fun z : Plane => {v : ℝ | (z.2 = 0 → v = 0) ∧ ∀ y ∈ K, c y = z → v = g y}
  have ht (z) : Convex ℝ (t z) := by
    intro a ha b hb r s _ _ hrs
    exact ⟨fun h => by rw [ha.1 h,hb.1 h,smul_zero,smul_zero,add_zero],
      fun y hy he => by rw [ha.2 y hy he,hb.2 y hy he,← add_smul,hrs,one_smul]⟩
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,Plane) (n := 2) ht
    (by
      intro z
      by_cases hd : z ∈ c '' (K ∩ tsupport g)
      · obtain ⟨x,⟨hx,hs⟩,rfl⟩ := hd
        obtain ⟨u,hu,he⟩ := from_image hc hK hi hr hg hx
        have hw := (hu.eventually (by norm_num)).and (he.and
          (continuous_snd.continuousAt.eventually (lt_mem_nhds (hz x hx hs))))
        refine ⟨_,hw,u,ContDiffOn.contMDiffOn (fun y hy => hy.1.contDiffWithinAt),?_⟩
        exact fun _ hy => ⟨fun h => (hy.2.2.ne' h).elim,hy.2.1⟩
      · have hm := ((hK.inter_right (isClosed_tsupport g)).image hc.continuous).isClosed
        refine ⟨_,hm.isOpen_compl.mem_nhds hd,fun _ => 0,contMDiffOn_const,?_⟩
        refine fun z hz => ⟨fun _ => rfl,fun y hy he => Eq.symm ?_⟩
        exact image_eq_zero_of_notMem_tsupport (fun hs => hz ⟨y,⟨hy,hs⟩,he⟩))
  exact ⟨f,f.contMDiff.contDiff,fun x => (hf (x,0)).1 rfl,fun x hx => (hf _).2 _ hx rfl⟩

end SingleControl.Chart
