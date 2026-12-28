module
public import SingleControl.InteriorFormula
public import SingleControl.InteriorMatching

/-!
# Compact families and nonlinear observations for interior forcing

Local saturation in the constant-force H¹ return space supplies the
terminal-norm approximation in Proposition 3.3 for an arbitrary finite
family of profiles. For the explicit profile the local hypothesis is
discharged by the translated rotations.
-/

@[expose] public noncomputable section
namespace SingleControl.Interior
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar Planar.Interior Planar.Interior.WallEvolution
open scoped Topology ContDiff
variable {Ω Γ ω₀ : Set Plane} {ν T b ε : ℝ} {F : ℝ → H Ω} {x : H Ω}
variable {ι K E : Type} [Fintype ι] [MetricSpace K] [CompactSpace K]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {w : ι → X Ω} {a : ℝ} {z : Plane}
set_option maxHeartbeats 1600000

/-- The controls have common compact support in the prescribed interval
and all time derivatives depend jointly continuously on parameter and time. -/
def Pack (b T : ℝ) (α : K → ι → ℝ → ℝ) : Prop :=
  (∀ p i, ContDiff ℝ ∞ (α p i)) ∧
  (∀ i (n : ℕ), Continuous (fun q : K × ℝ => iteratedDeriv n (α q.1 i) q.2)) ∧
  ∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo b T ∧ ∀ p i, tsupport (α p i) ⊆ J

/-- Strong uniform approximation of an arbitrary compact family. All
parameters use the same initial state, forcing, clock and viscosity. -/
theorem compact_family (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : LocallySaturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (V : C(K,X Ω)) (hε : 0 < ε) :
    ∃ (α : K → ι → ℝ → ℝ) (U : C(K,X Ω)), Pack b T α ∧
      (∀ p, Solves Ω ν T x (Multiple.drive F w (α p)) (U p)) ∧
      ∀ p, ‖U p - V p‖ < ε := by
  rw [restrict_Ioo_eq_restrict_Icc] at hf
  obtain ⟨l,hbl,hlt⟩ := exists_between hbt
  have hl := hb.trans_lt hbl
  have hf₀ := hf.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right hlt.le))
  obtain ⟨e⟩ := dom.exists_energy_velocity hl hν x hx F hf₀
  let u := strongValue Ω (e.U l)
  have hu : val Ω u = e.U l := e.strong_value dom (dom.strong_evolution hν) hf₀ l ⟨hl,le_rfl⟩
  let Y := ContinuousMap.const K u
  have hG := Planar.FreeControl.shift hf hl.le le_rfl
  have h₁ := (FixedWall.available_and_curl_range hν hf (FixedWall.hasPatch hν hf hw hs)).1
  have hden : Dense (Multiple.family K ν (T-l) Y (fun t => F (l+t)) w) := by
    apply FixedWall.dense_of_all _ (Multiple.nonempty dom hν (sub_pos.mpr hlt) hG Y w)
    intro v
    exact FixedWall.translations_le hl.le (sub_pos.mpr hlt) (by rw [add_sub_cancel]) Y
      ((FixedWall.available_iff dom hν hf).mp (h₁ v))
  obtain ⟨U,hU,hclose⟩ := hden.exists_dist_lt V hε
  obtain ⟨α,hα,hd,⟨J,hJ,hj,hsub⟩,hend⟩ := Multiple.actual_clock hU
  refine ⟨α,U,⟨hα,hd,J,hJ,hj.trans (Ioo_subset_Ioo hbl.le le_rfl),hsub⟩,?_,?_⟩
  · intro p
    have hp : ∀ i, Pulse T (α p i) := fun i =>
      ⟨hα p i,hJ.of_isClosed_subset (isClosed_tsupport _) (hsub p i),
        (hsub p i).trans (hj.trans (Ioo_subset_Ioo hl.le le_rfl))⟩
    have hEq : EqOn (Multiple.drive F w (α p)) F (Icc 0 l) := by
      intro t ht
      exact Multiple.drive_eq F w fun i => image_eq_zero_of_notMem_tsupport
        (fun hm => ht.2.not_gt (hj (hsub p i hm)).1)
    obtain ⟨s,hs⟩ := hend p
    exact joining dom hν hl hlt hx hf₀ (Multiple.drive_mem hp hf w) hEq e hu ⟨s,hs.symm⟩
  · rw [dist_comm] at hclose
    intro p
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_lt_iff hε).mp hclose p

/-- Admissible endpoints using a prescribed interval and finitely many fixed fields. -/
def Reach (ν b T : ℝ) (x : H Ω) (F : ℝ → H Ω) (w : ι → X Ω) : Set (X Ω) :=
  {y | ∃ α : ι → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i) ∧
    tsupport (α i) ⊆ Ioo b T) ∧ Solves Ω ν T x (Multiple.drive F w α) y}

theorem dense_reach (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : LocallySaturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) :
    DenseFamilies (Reach ν b T x F w) := by
  intro K _ _ V ε hε
  obtain ⟨α,U,⟨hα,_,J,hJ,hj,hsub⟩,hU,hclose⟩ :=
    compact_family dom hw hs hν hb hbt hx hf V hε
  exact ⟨U,fun p => ⟨α p,fun i => ⟨hα p i,hJ.of_isClosed_subset
    (isClosed_tsupport _) (hsub p i),(hsub p i).trans hj⟩,hU p⟩,hclose⟩

/-- Nonlinear observations for any locally saturating finite family,
including the disk with no direct input of angular momentum. -/
theorem nonlinear_of_saturation (dom : Domain Ω Γ) (hw : FixedWall.Profiles w)
    (hs : LocallySaturating dom (range w))
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : x ∈ Solenoidal Ω)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) {v : X Ω}
    {G : X Ω → E} {D : X Ω →L[ℝ] E} (hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y)
    (hd : HasFDerivAt G D v) (hsurj : Function.Surjective D) (hε : 0 < ε) :
    ∃ y ∈ Reach ν b T x F w, ‖y-v‖ < ε ∧ G y = G v :=
  nonlinear_match (dense_reach dom hw hs hν hb hbt hx hf) hc hd hsurj hε

/-- The fixed profile, in the physical H¹ and L² models at once. -/
theorem field_saturation (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀) :
    ∃ q : X Ω, val Ω q = field Ω ha z ∧
      FixedWall.Profiles (fun _ : Unit => q) ∧
      LocallySaturating d.wall (range (fun _ : Unit => q)) := by
  obtain ⟨hsm,hc,hl,hd,q,he,hs⟩ := weighted_saturation d hsub ha hω
    (s₁ := 1) (s₂ := 1) (s₃ := 1) (by norm_num)
  refine ⟨q,?_,fun _ => ⟨_,hsm,hc,hl.trans hsub,hd,he⟩,?_⟩
  · apply Lp.ext
    rw [unit_weights,← formula_eq ha] at he
    unfold field ofTest
    exact he.trans (MemLp.coeFn_toLp _).symm
  · rwa [range_const]

private theorem one_signal (F : ℝ → H Ω) (q : X Ω) (α : Unit → ℝ → ℝ) :
    Multiple.drive F (fun _ : Unit => q) α = (fun t => F t + α () t • val Ω q) := by
  funext t
  simp [Multiple.drive]

/-- Theorem 2.1, with a common compactly supported smooth control family
and approximation in the uniform H¹ metric. -/
theorem interior_families (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) (V : C(K,X Ω)) (hε : 0 < ε) :
    ∃ (α : K → ℝ → ℝ) (U : C(K,X Ω)),
      (∀ p, ContDiff ℝ ∞ (α p)) ∧
      (∀ n : ℕ, Continuous (fun q : K × ℝ => iteratedDeriv n (α q.1) q.2)) ∧
      (∃ J : Set ℝ, IsCompact J ∧ J ⊆ Ioo b T ∧ ∀ p, tsupport (α p) ⊆ J) ∧
      (∀ p, Solves Ω ν T x (fun t => F t + α p t • field Ω ha z) (U p)) ∧
      ∀ p, ‖U p - V p‖ < ε := by
  obtain ⟨q,hq,hw,hs⟩ := field_saturation d hsub ha hω
  obtain ⟨α,U,⟨hα,hd,J,hJ,hj,hsub⟩,hU,hclose⟩ :=
    compact_family d.wall hw hs hν hb hbt ((orthogonal_iff d x).mp hx) hf V hε
  refine ⟨fun p => α p (),U,fun p => hα p (),hd (),⟨J,hJ,hj,fun p => hsub p ()⟩,?_,hclose⟩
  intro p
  simpa only [one_signal,hq] using hU p

/-- The nonlinear conclusion for the literal three-vortex field. -/
theorem interior_nonlinear (d : SmoothDomain Ω) (hsub : ω₀ ⊆ Ω)
    (ha : 0 < a) (hω : ClosedDisk z (3*a) ⊆ ω₀)
    (hν : 0 < ν) (hb : 0 ≤ b) (hbt : b < T) (hx : Orthogonal Ω x)
    (hf : MemLp F 2 (volume.restrict (Ioo 0 T))) {v : X Ω}
    {G : X Ω → E} {D : X Ω →L[ℝ] E} (hc : ∀ᶠ y in 𝓝 v, ContinuousAt G y)
    (hd : HasFDerivAt G D v) (hsurj : Function.Surjective D) (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      ∃ y : X Ω, Solves Ω ν T x (fun t => F t + α t • field Ω ha z) y ∧
        ‖y-v‖ < ε ∧ G y = G v := by
  obtain ⟨q,hq,hw,hs⟩ := field_saturation d hsub ha hω
  obtain ⟨y,⟨α,hα,hy⟩,he,hg⟩ := nonlinear_of_saturation d.wall hw hs hν hb hbt
    ((orthogonal_iff d x).mp hx) hf hc hd hsurj hε
  exact ⟨α (),(hα ()).1,(hα ()).2.1,(hα ()).2.2,y,by
    simpa only [one_signal,hq] using hy,he,hg⟩

end SingleControl.Interior
