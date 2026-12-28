module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import ControlFoundations.SmoothGluing
public import ControlFoundations.FourierIncrements

/-!
# Compact families of trajectories with smooth time controls

The reachable set in this evolution already requires compact support
of every time coefficient in the open control interval. In particular
there is no change of control after choosing a parameter by a fixed
point theorem. The direction condition concerns continuous endpoint
families for shifts by a single pair of opposite frequencies.
-/

@[expose] public section
noncomputable section
namespace ControlFoundations.SmoothFamily

open Set Metric FlowAnalysis RealSmoothSobolev TorusSobolev PhysicalPhaseSpace
open PhysicalControlReachability PhysicalActuatorCoefficients PhysicalControlWords
open PhysicalObservations (strong)
open FamilyPhysical (direction state freeState OneFrequency polynomials decompose_frequency
  dense_polynomials)
open Families PhysicalEndpointExtension

attribute [local irreducible] TorusSobolev.HasOrder

variable {ν T : ℝ} {m : ℕ} {g : Fin 2 → SmoothField}

/-- At each parameter there is a controlled physical trajectory with
smooth time coefficients compactly supported inside the interval. -/
def Reach (m : ℕ) (ν : ℝ) (g : Fin 2 → SmoothField) (T : ℝ)
    (x y : smoothStates m) : Prop :=
  ∃ w : Trajectory m ν (physicalSpan g) T x.val y.val, ∃ c : ℝ → Fin 2 → ℝ,
    IsAdmissible T w.switches c ∧ ContDiff ℝ (⊤ : ℕ∞) c ∧
    tsupport c ⊆ Ioo 0 T ∧ (∀ t, w.force t = ∑ i, c t i • g i)

theorem Reach.append {S : ℝ} {x y z : smoothStates m}
    (h : Reach m ν g T x y) (h' : Reach m ν g S y z) :
    Reach m ν g (T+S) x z := by
  obtain ⟨a,_,_,hc,hcs,hcf⟩ := h
  obtain ⟨b,_,_,hd,hds,hdf⟩ := h'
  exact SmoothGluing.append a b hc hcs hcf hd hds hdf

theorem Reach.momentum {x y : smoothStates m}
    (h : Reach m ν g T x y) (hg : ∀ i, PhysicalMean.physicalMean (g i) = 0) :
    PhysicalControlMomentum.momentum m y.val = PhysicalControlMomentum.momentum m x.val := by
  obtain ⟨a,_⟩ := h
  exact SmoothGluing.conserved a hg

theorem free (hν : 0 < ν) (m : ℕ) (g : Fin 2 → SmoothField) (hT : 0 ≤ T)
    (v : SmoothField) (hv : v ∈ solenoidalFields) :
    Reach m ν g T (state m v hv) (freeState hν m v hv T) := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let w := ofArc (freeArc D m (physicalSpan g) v hv hT)
  have hs : tsupport (0 : ℝ → Fin 2 → ℝ) ⊆ Ioo 0 T := by simp
  refine ⟨w,0,SmoothGluing.admissible_of_continuous _ continuous_zero hs,
    contDiff_const,hs,?_⟩
  intro t
  change (0 : SmoothField) = ∑ i, (0 : ℝ) • g i
  simp

/-- Idle evolution can depend continuously on the entire incoming family. -/
theorem free_endpoint (hν : 0 < ν) (m : ℕ) (g : Fin 2 → SmoothField) (hT : 0 ≤ T) :
    ∃ e : C(smoothStates m, smoothStates m), ∀ u, Reach m ν g T u (e u) := by
  let D := ConstructedSmoothEvolution.freeData ν hν
  let Ψ := CanonicalFreeEndpoint.endpoint hν D m
  let φ := extend (m : ℝ) Ψ T
  have hc : Continuous φ :=
    extend_continuous _ Ψ (CanonicalFreeEndpoint.endpoint_continuous hν D m) T
  have hcomp := extend_compatible D m Ψ (CanonicalFreeEndpoint.endpoint_compatible hν D m)
  have hex : ∀ u : smoothStates m, ∃ w : smoothStates m, w.val = φ u.val ∧ Reach m ν g T u w := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv,rfl⟩ := (mem_smoothStates_iff m u).mp hu
    refine ⟨freeState hν m v hv T,?_,free hν m g hT v hv⟩
    exact (hcomp T hT v hv).symm
  choose w hw hw' using hex
  have hwc : Continuous w := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    exact (hc.comp continuous_subtype_val).congr (fun u => (hw u).symm)
  exact ⟨⟨w,hwc⟩,hw'⟩

/-- The common starting and ending times are retained at each join. -/
def evolution (K : Type*) [TopologicalSpace K] (hν : 0 < ν)
    (m : ℕ) (g : Fin 2 → SmoothField) (T : ℝ) :
    Evolution C(K,smoothStates m) where
  terminalTime := T
  reaches a b U W := ∀ p, Reach m ν g (b-a) (U p) (W p)
  concatenate := by
    intro a b c U V W h₁ h₂ p
    rw [show c-a = b-a + (c-b) by ring]
    exact (h₁ p).append (h₂ p)
  endpoint := by
    intro a b _ _ hab U
    obtain ⟨e,he⟩ := free_endpoint hν m g (sub_nonneg.mpr hab.le)
    exact ⟨e.comp U,fun p => he (U p)⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The amplitude is allowed to vary continuously over a compact parameter
space. Both the incoming family and its small perturbations are measured
in the uniform Hᵐ norm. -/
def Available (e : Evolution C(K,smoothStates m)) (d : strong m) : Prop :=
  ∀ U : C(K,smoothStates m), ∀ a : C(K,ℝ),
    e.Relates U (U + a • ContinuousMap.const K (direction m d))

theorem Available.add {e : Evolution C(K,smoothStates m)} {d f : strong m}
    (hd : Available e d) (hf : Available e f) : Available e (d+f) := by
  intro U a
  have h := e.trans (hd U a) (hf _ a)
  have he : U + a • ContinuousMap.const K (direction m d) +
      a • ContinuousMap.const K (direction m f) =
      U + a • ContinuousMap.const K (direction m (d+f)) := by
    ext1 p
    change U p + a p • direction m d + a p • direction m f =
      U p + a p • direction m (d+f)
    rw [map_add,smul_add,add_assoc]
  rwa [he] at h

theorem Available.smul {e : Evolution C(K,smoothStates m)} {d : strong m}
    (hd : Available e d) (r : ℝ) : Available e (r • d) := by
  intro U a
  have h := hd U (a * ContinuousMap.const K r)
  have he : U + (a * ContinuousMap.const K r) • ContinuousMap.const K (direction m d) =
      U + a • ContinuousMap.const K (direction m (r • d)) := by
    ext1 p
    change U p + (a p * r) • direction m d = U p + a p • direction m (r • d)
    rw [map_smul,smul_smul]
  rwa [he] at h

theorem isClosed_available (e : Evolution C(K,smoothStates m)) :
    IsClosed {d : strong m | Available e d} := by
  apply isClosed_of_closure_subset
  intro d hd U a
  let F := fun f : strong m => U + a • ContinuousMap.const K (direction m f)
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (U.continuous.comp continuous_snd).add
      ((a.continuous.comp continuous_snd).smul ((direction m).continuous.comp continuous_fst))
  exact closure_minimal (s := {f : strong m | Available e f})
    (t := F ⁻¹' {Y | e.Relates U Y}) (fun _ h => h U a)
    ((e.isClosed_targets U).preimage hc) hd

/-- The only remaining scalar directions to be verified are the individual
Fourier pairs. This reduction holds for any evolution on the family space. -/
theorem available_of_modes (e : Evolution C(K,smoothStates m))
    (hf : ∀ d : strong m, OneFrequency d → Available e d) (d : strong m) :
    Available e d := by
  have h : polynomials m ⊆ {v : strong m | Available e v} := by
    rintro f ⟨S,hS⟩
    induction S using Finset.induction_on generalizing f with
    | empty => exact hf f ⟨0,fun k _ _ => hS k (Finset.notMem_empty k)⟩
    | @insert k S _ ih =>
      obtain ⟨w,hw,hw'⟩ := decompose_frequency f k
      have hs : ∀ l ∉ S, TorusFourier.fourier (f-w).val.val l = 0 := by
        intro l hl
        rw [hw']
        split_ifs with h
        · rfl
        · exact hS l (by
            rw [Finset.mem_insert]
            rintro (rfl|hl')
            · exact h (RealSobolevDensity.subset_symmetricSet _ (Finset.mem_singleton_self _))
            · exact hl hl')
      have hadd := (hf w hw).add (ih hs)
      rwa [add_sub_cancel] at hadd
  exact closure_minimal h (isClosed_available e) (dense_polynomials m d)

def ModeDirections (K : Type*) [TopologicalSpace K] [CompactSpace K]
    (hν : 0 < ν) (m : ℕ) (g : Fin 2 → SmoothField) (T : ℝ) : Prop :=
  ∀ d : strong m, OneFrequency d → Available (evolution K hν m g T) d

end ControlFoundations.SmoothFamily
