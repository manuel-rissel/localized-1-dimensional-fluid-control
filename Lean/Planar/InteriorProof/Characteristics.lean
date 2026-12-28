module

public import Planar.InteriorProof.Sample

/-! # Density from classical particle trajectories -/

@[expose] public noncomputable section
namespace Planar.Interior.Passage
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace ContDiff
variable {Ω Γ : Set Plane}
set_option maxHeartbeats 1500000

variable {dom : Domain Ω Γ} {Y : Motion Ω} {S : ℝ}
  {V : ℝ → Plane → Plane} {Φ : ℝ → ℝ → Plane → Plane}

/-- Φ s t follows a particle from t to s. Only the derivative at the
starting time is required. In particular the chosen extension of the
velocity outside the physical time interval is immaterial. -/
structure Characteristics (Ω : Set Plane) (S : ℝ) (V : ℝ → Plane → Plane)
    (Φ : ℝ → ℝ → Plane → Plane) : Prop where
  smooth : ∀ s, ContDiff ℝ ∞ (Function.uncurry (Φ s))
  identity : ∀ t x, Φ t t x = x
  comp : ∀ s r t x, Φ s r (Φ r t x) = Φ s t x
  maps : ∀ s t, MapsTo (Φ s t) Ω Ω
  tangent : ∀ t ∈ Icc 0 S, ∀ x ∈ Ω, HasDerivAt (fun r => Φ r t x) (V t x) t

theorem Characteristics.pull_inside (hf : Characteristics Ω S V Φ)
    {f : Plane → ℝ} (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ω) (s t : ℝ) :
    tsupport (f ∘ Φ s t) ⊆ Ω := by
  have hi := hc.isCompact.image (smooth_slice (hf.smooth t) s).continuous
  refine (closure_minimal ?_ hi.isClosed).trans (image_subset_iff.mpr
    (fun x hx => hf.maps _ _ (hs hx)))
  intro x hx
  exact ⟨Φ s t x,subset_tsupport f hx,by rw [hf.comp,hf.identity]⟩

theorem Characteristics.derivative (hf : Characteristics Ω S V Φ)
    {f : Plane → ℝ} (hs : ContDiff ℝ ∞ f) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S)
    {x : Plane} (hx : x ∈ Ω) :
    fderiv ℝ (Function.uncurry (fun u => f ∘ Φ s u)) (t,x) (1,V t x) = 0 := by
  have h := (hasDerivAt_id' t).prodMk (hf.tangent _ ht x hx)
  have hh := ((hs.comp (hf.smooth s)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
  have he : (fun u : ℝ => f (Φ s u (Φ u t x))) = fun _ => f (Φ s t x) := by
    funext u
    rw [hf.comp]
  change HasDerivAt (fun u : ℝ => f (Φ s u (Φ u t x)))
    (fderiv ℝ (Function.uncurry (fun u => f ∘ Φ s u)) (t,Φ t t x) (1,V t x)) t at hh
  rw [he,hf.identity] at hh
  exact hh.unique (hasDerivAt_const t _)

/-- Transporting a single arbitrary scalar test through any fixed time
gives the required density. Conservation of the flow Jacobian is not
needed for this implication. -/
theorem rich_of_characteristics (hf : Characteristics Ω S V Φ)
    (hvel : ∀ t ∈ Icc 0 S, Velocity dom (Y.q t) (V t)) : Rich dom Y S := by
  intro s _
  apply Dense.mono _ (testSpace_dense dom.isOpen)
  rintro _ ⟨q,rfl⟩
  let f := representative Ω q
  let g := fun t => f ∘ Φ s t
  have hq := representative_represents q
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := hq.1.comp (hf.smooth s)
  have hs : ∀ t, tsupport (g t) ⊆ Ω := hf.pull_inside hq.2.1 hq.2.2.1 s
  let P := sample dom hg hs
  have he : Travels dom Y S P := by
    intro t ht
    refine ⟨sample_valid dom hg hs t,?_⟩
    apply Lp.ext
    filter_upwards [sample_dt dom hg hs t, sample_advection dom hg hs (hvel t ht) t,
      Lp.coeFn_neg ((P.q t).2.2.1 (Y.q t).1),ae_restrict_mem dom.isOpen.measurableSet]
      with x hd ha hn hx
    have hr : fderiv ℝ (Function.uncurry g) (t,x) (1,V t x) = 0 :=
      hf.derivative hq.1 s ht hx
    rw [split_derivative hg] at hr
    rw [hn,Pi.neg_apply]
    exact hd.trans ((eq_neg_of_add_eq_zero_left hr).trans (congrArg Neg.neg ha.symm))
  refine ⟨⟨P,he⟩,?_⟩
  apply Lp.ext
  have hgs : g s = f := funext fun x => congrArg f (hf.identity s x)
  have h := sample_ae dom hg hs s
  rw [hgs] at h
  exact h.trans hq.2.2.2

end Planar.Interior.Passage
