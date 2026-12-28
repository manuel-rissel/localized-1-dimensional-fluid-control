module
public import SingleControl.EnergyPath
public import Planar.TorusCriterion.Control
public import ControlFoundations.SmoothCurlSeparation

/-!
# The two topologies and two forcing rules on the torus

The unit-cell realization at order m identifies the phase with the
closure of smooth solenoidal, mean-zero fields. All return spaces test
the graph of the linearized equation in the corresponding norm.
-/
@[expose] public noncomputable section
namespace SingleControl.Energy.Torus
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl Planar.TorusCriterion
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open PhysicalSobolevLowering (lowerNat lowerNat_realize)
open PhysicalMeanZeroDensity (meanPlane meanPlane_continuous meanPlane_realize)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open SmoothCurlSeparation (lifted mem_lifted realize_mem_lifted closed_lifted)
open LocalTorusForcing (toTorus)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 600000
variable {m : ℕ} {H : Submodule ℝ SmoothField} {E : Submodule ℝ (Sobolev (m:ℝ))}
  {k : Forcing} {S s : ℝ} {F Y : ℝ → SmoothField}

/-- Constant paths of the force and smooth time-dependent forces are
both allowed. The reference increment has zero mean at each time. -/
structure Path (k : Forcing) (S : ℝ) (Y F : ℝ → SmoothField) : Prop where
  motion : Motion 0 S Y F
  mean : ∀ t ∈ Icc 0 S, physicalMean (Y t) = 0
  force : ∀ t ∈ Icc 0 S, F t ∈ solenoidalFields ∧ physicalMean (F t) = 0
  smoothForce : ContDiff ℝ ∞ (Function.uncurry (fun t => (F t).val))
  continuous : ∀ n, ContinuousOn (fun t => realize n (F t)) (Icc 0 S)
  kind : k = .varying ∨ ∃ d : SmoothField, F = fun _ => d

def Graph (m : ℕ) (Y : ℝ → SmoothField) (s S : ℝ) : Set (Sobolev (m:ℝ) × Sobolev (m:ℝ)) :=
  closure {p : Sobolev (m:ℝ) × Sobolev (m:ℝ) |
    ∃ Z, Linearized Y s S Z ∧ physicalMean (Z s) = 0 ∧ physicalMean (Z S) = 0 ∧
      p = (realize m (Z s),realize m (Z S))}

def Stable (m : ℕ) (k : Forcing) (E : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∀ S : ℝ, 0 < S → ∀ Y F, Path k S Y F → realize m (Y 0) ∈ E → realize m (Y S) ∈ E →
    (∀ t ∈ Icc 0 S, realize m (F t) ∈ E) → ∀ s ∈ Icc 0 S, ∀ x y,
      (x,y) ∈ Graph m Y s S → x ∈ E → y ∈ E

def Admissible (m : ℕ) (k : Forcing) (H : Submodule ℝ SmoothField)
    (E : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  H ≤ E.comap (realize m) ∧ IsClosed (E : Set (Sobolev (m:ℝ))) ∧ Stable m k E

def space (m : ℕ) (k : Forcing) (H : Submodule ℝ SmoothField) :=
  sInf {E | Admissible m k H E}

theorem minimal (he : Admissible m k H E) : space m k H ≤ E := sInf_le he

theorem admissible_space (m : ℕ) (k : Forcing) (H : Submodule ℝ SmoothField) :
    Admissible m k H (space m k H) := by
  refine ⟨fun _ hw => Submodule.mem_sInf.mpr fun _ he => he.1 hw,?_,?_⟩
  · rw [space,Submodule.coe_sInf]
    exact isClosed_biInter fun _ h => h.2.1
  intro S hS Y F h h₀ h₁ hf s hs x y hxy hx
  exact Submodule.mem_sInf.mpr fun _ he =>
    he.2.2 S hS Y F h (minimal he h₀) (minimal he h₁) (fun t ht => minimal he (hf t ht))
      s hs x y hxy (minimal he hx)

theorem le_phase (hH : H ≤ (strong m).comap (realize m)) :
    space m k H ≤ (strong m).topologicalClosure := by
  refine minimal ⟨hH.trans (Submodule.comap_mono (strong m).le_topologicalClosure),
    (strong m).isClosed_topologicalClosure,?_⟩
  intro S _ Y _ _ _ _ _ s hs x y hp _
  refine closure_minimal (t := Prod.snd ⁻¹' closure (strong m : Set (Sobolev (m:ℝ))))
    ?_ (isClosed_closure.preimage continuous_snd) hp
  rintro _ ⟨Z,hz,_,he,rfl⟩
  exact subset_closure ((mem_strong_iff m _).mpr
    ⟨Z S,hz.sol S (right_mem_Icc.mpr hs.2),he,rfl⟩)

theorem mean_zero (hH : H ≤ (strong m).comap (realize m))
    (v : SmoothField) (hv : realize m v ∈ space m k H) : physicalMean v = 0 := by
  rw [← meanPlane_realize m v]
  apply closure_minimal (s := (strong m : Set (Sobolev (m:ℝ)))) (t := {z | meanPlane m z = 0}) _
    (isClosed_eq (meanPlane_continuous m) continuous_const) (le_phase hH hv)
  intro z hz
  obtain ⟨v,_,hm,rfl⟩ := (mem_strong_iff m _).mp hz
  exact (meanPlane_realize m v).trans hm

private theorem map_pairs {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {P : Set (A × A)} {Q : Set (B × B)} (hf : Continuous f)
    (h : ∀ p ∈ P, (f p.1,f p.2) ∈ Q) {x y : A}
    (hp : (x,y) ∈ closure P) : (f x,f y) ∈ closure Q := by
  have hc : Continuous (fun p : A × A => (f p.1,f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  exact closure_minimal (t := (fun p : A × A => (f p.1,f p.2)) ⁻¹' closure Q)
    (fun p hp => subset_closure (h p hp)) (isClosed_closure.preimage hc) hp

theorem pull_graph (hm : m ≤ 1) {x y : H1} (hg : propagates Y s S x y) :
    (lowerNat m 1 hm x,lowerNat m 1 hm y) ∈ Graph m Y s S := by
  unfold Graph
  refine map_pairs (lowerNat m 1 hm).continuous (P := smoothPairs Y s S) ?_ hg
  rintro _ ⟨Z,hz,hi,he,rfl⟩
  exact ⟨Z,hz,hi,he,Prod.ext (lowerNat_realize _ _ hm _) (lowerNat_realize _ _ hm _)⟩

theorem Stable.pull (hm : m ≤ 1) (he : Stable m k E) :
    Returns (lifted E hm) := by
  intro S hS D Y hd hμ hy hY h₀ h₁ hD s hs x y hp hx
  have hpath : Path k S Y (fun _ => D) :=
    ⟨hy,hY,fun _ _ => ⟨hd,hμ⟩,(smooth _).comp contDiff_snd,fun _ => continuousOn_const,.inr ⟨D,rfl⟩⟩
  exact (mem_lifted hm y).mpr (he S hS Y _ hpath ((realize_mem_lifted hm _).mp h₀)
    ((realize_mem_lifted hm _).mp h₁) (fun _ _ => (realize_mem_lifted hm _).mp hD) s hs
    _ _ (pull_graph hm hp) ((mem_lifted hm x).mp hx))

def Local (m : ℕ) (E : Submodule ℝ (Sobolev (m:ℝ))) : Prop :=
  ∃ z r, 0 < r ∧ 2*r < 1 ∧ ∀ u : SmoothField, u ∈ solenoidalFields →
    supportedIn u (toTorus '' disk z r) → realize m (B u) ∈ E

theorem local_sources (hm : m ≤ 1) (hc : IsClosed (E : Set (Sobolev (m:ℝ))))
    (hr : Stable m k E) (hz : ∀ v : SmoothField, realize m v ∈ E → physicalMean v = 0)
    (hl : Local m E) : strong m ≤ E := by
  have hc' := closed_lifted hc hm
  have he := realize_mem_lifted (A := E) hm
  have hz' (v : SmoothField) (hv : realize 1 v ∈ lifted E hm) := hz v ((he v).mp hv)
  obtain ⟨z,r,hp,_,hl⟩ := hl
  obtain ⟨O,ho,hn,h⟩ := Planar.TorusCriterion.local_sources hc' (hr.pull hm) hz' (z := z) hp
    (fun u hu hs => (he _).mpr (hl u hu hs))
  intro v hv
  obtain ⟨u,hu,hμ,rfl⟩ := (mem_strong_iff _ _).mp hv
  exact (he u).mp (AdjointPropagation.all_directions hc' (preserves (hr.pull hm) hz')
    hz' ho hn h _ hu hμ)

theorem table (hm : m ≤ 1) (k : Forcing) (hH : H ≤ (strong m).comap (realize m)) :
    Local m (space m k H) ↔ space m k H = (strong m).topologicalClosure := by
  obtain ⟨_,hc,hr⟩ := admissible_space m k H
  constructor
  · intro hl
    exact le_antisymm (le_phase hH) (closure_minimal
      (s := (strong m : Set (Sobolev (m:ℝ)))) (t := (space m k H : Set (Sobolev (m:ℝ))))
      (local_sources hm hc hr (mean_zero hH) hl) hc)
  · intro he
    rw [he]
    exact ⟨0,1/4,by norm_num,by norm_num,fun u hu _ => (strong m).le_topologicalClosure
      ((mem_strong_iff _ _).mpr ⟨B u,B_sol u,B_mean hu,rfl⟩)⟩

/-- Both torus entries of Theorem 4.2, for either forcing rule. -/
theorem theorem_4_2_torus {ι : Type} (g : ι → SmoothField)
    (hg : ∀ i, g i ∈ solenoidalFields) (hz : ∀ i, physicalMean (g i) = 0)
    (m : ℕ) (hm : m ≤ 1) (k : Forcing) :
    Local m (space m k (spanFamily g)) ↔
      space m k (spanFamily g) = (strong m).topologicalClosure := by
  refine table hm k (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact (mem_strong_iff m _).mpr ⟨g i,hg i,hz i,rfl⟩

theorem constant_one (H : Submodule ℝ SmoothField) : space 1 .constant H = generated H := by
  have he : ∀ A : Submodule ℝ H1, Stable 1 .constant A ↔ Returns A := by
    intro A
    constructor
    · intro h S hS F Y hd hμ hy hY h₀ h₁ hF s hs x y hp hx
      exact h S hS Y (fun _ => F)
        ⟨hy,hY,fun _ _ => ⟨hd,hμ⟩,(smooth _).comp contDiff_snd,fun _ => continuousOn_const,.inr ⟨_,rfl⟩⟩
        h₀ h₁ (fun _ _ => hF) s hs x y hp hx
    · intro h S hS Y F hp h₀ h₁ hF s hs x y hxy hx
      rcases hp.kind with hfalse|⟨d,rfl⟩
      · cases hfalse
      obtain ⟨hd,hμ⟩ := hp.force 0 (left_mem_Icc.mpr hS.le)
      exact h S hS d Y hd hμ hp.motion hp.mean h₀ h₁ (hF 0 (left_mem_Icc.mpr hS.le))
        s hs x y hxy hx
  simp only [space,Admissible,he,generated,Planar.FourierControl.admissible]

end SingleControl.Energy.Torus
