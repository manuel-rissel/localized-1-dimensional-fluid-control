module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.TorusRotation.Periodic
public import Planar.TwoDisk.Differences

/-! # Compact divergence-free velocities in one flat chart -/

@[expose] public noncomputable section
namespace Planar.TorusCriterion
open Set Filter MeasureTheory FlowAnalysis ControlFoundations Planar.FourierControl
open RealSmoothSobolev (SmoothField realize smooth periodic)
open PhysicalPhaseSpace (solenoidalFields)
open PhysicalMean (physicalMean)
open TorusSobolev (Sobolev)
open ControlFoundations.PhysicalObservations (strong mem_strong_iff)
open scoped Topology ContDiff
attribute [local irreducible] TorusSobolev.HasOrder
set_option maxHeartbeats 1500000

open Planar.Interior
open Planar.Interior.TwoDisk (Supported Steady Core Separates rotate)
open PhysicalStress (divergence)
open GlobalVectorCalculus (planarCurl)
open LocalTorusForcing (toTorus toTorus_shift toTorus_surjective toTorus_continuous)
open PhysicalMean (quotient quotient_toTorus)
open PeriodicVortices (periodizeVector periodizeVector_shift)
open Periodization (periodize shift Lattice)
open scoped Real ComplexConjugate
local notation "P" => (ℝ × ℝ)
local notation "χ" => Complex.equivRealProdCLM
local notation "ℭ" => Complex.equivRealProdCLM.symm
local notation "𝔻" => Planar.Interior.Shifts.disk
local notation "ℒ" => FlowAnalysis.LinearizedVorticityOperator.mixed
variable {O K : Set P} {u v w : P → P} {f g : P → ℝ} {x p z : P} {α q : ℂ}
variable {A : Submodule ℝ H1} {U V W : SmoothField}
variable {s S t r a b ρ R L : ℝ}

/-- One flat chart. The quotient must be injective only on this open set. -/
structure Flat (O : Set P) : Prop where
  isOpen : IsOpen O
  inj : InjOn toTorus O

def onTorus (U : SmoothField) : TorusFourier.Torus → P := quotient U (smooth U) (periodic U)

theorem onTorus_apply (U : SmoothField) (x : P) : onTorus U (toTorus x) = U.val x :=
  quotient_toTorus ..

theorem torus_congr (U : SmoothField) (h : toTorus x = toTorus z) : U.val x = U.val z := by
  rw [← onTorus_apply,← onTorus_apply,h]

/-- Chart identification with the smooth torus extension by zero. -/
structure Represents (O : Set P) (u : P → P) (U : SmoothField) : Prop where
  eq : EqOn U.val u O
  supp : tsupport (onTorus U) ⊆ toTorus '' O

theorem Represents.zero : Represents O 0 0 := by
  refine ⟨fun _ _ => rfl,?_⟩
  have he : onTorus (0:SmoothField) = 0 := by
    ext1 y
    obtain ⟨x,rfl⟩ := toTorus_surjective y
    rfl
  rw [he,tsupport_zero]
  exact empty_subset _

theorem Represents.add (h : Represents O u U) (h' : Represents O v V) :
    Represents O (u+v) (U+V) := ⟨fun _ hx => congrArg₂ (· + ·) (h.eq hx) (h'.eq hx),
    supportedIn.add (u := U) (v := V) h.supp h'.supp⟩

theorem Represents.smul (h : Represents O u U) (a : ℝ) : Represents O (a • u) (a • U) := by
  have he : onTorus (a • U) = a • onTorus U := by
    ext1 y
    obtain ⟨x,rfl⟩ := toTorus_surjective y
    rfl
  refine ⟨fun _ hx => congrArg (a • ·) (h.eq hx),?_⟩
  rw [he]
  exact (tsupport_smul_subset_right (fun _ => a) (onTorus U)).trans h.supp

theorem Represents.sub (h : Represents O u U) (h' : Represents O v V) :
    Represents O (u-v) (U-V) := by
  rw [sub_eq_add_neg,sub_eq_add_neg,← neg_one_smul ℝ v,← neg_one_smul ℝ V]
  exact h.add (h'.smul _)

theorem Represents.unique (h : Represents O u U) (h' : Represents O u V) : U = V := by
  apply Subtype.ext
  funext x
  by_cases hx : toTorus x ∈ toTorus '' O
  · obtain ⟨y,hy,he⟩ := hx
    rw [torus_congr U he.symm,torus_congr V he.symm,h.eq hy,h'.eq hy]
  · rw [← onTorus_apply,← onTorus_apply,image_eq_zero_of_notMem_tsupport (mt (@h.supp _) hx),
      image_eq_zero_of_notMem_tsupport (mt (@h'.supp _) hx)]

/-- A pullback of the order-one subspace to planar representatives. -/
def chartSpace (O : Set P) (A : Submodule ℝ H1) : Submodule ℝ (P → P) where
  carrier := {u | ∃ U, Represents O u U ∧ realize 1 U ∈ A}
  zero_mem' := ⟨0,Represents.zero,by rw [map_zero]; exact A.zero_mem⟩
  add_mem' := by
    rintro u v ⟨U,hU,hu⟩ ⟨V,hV,hv⟩
    exact ⟨_,hU.add hV,by rw [map_add]; exact A.add_mem hu hv⟩
  smul_mem' := by
    rintro a u ⟨U,hU,hu⟩
    exact ⟨_,hU.smul a,by rw [map_smul]; exact A.smul_mem _ hu⟩

theorem Represents.mem (h : Represents O u U) :
    u ∈ chartSpace O A ↔ realize 1 U ∈ A := by
  refine ⟨?_,fun hu => ⟨U,h,hu⟩⟩
  rintro ⟨V,hV,hv⟩
  rwa [h.unique hV]

theorem Flat.periodize_eq (ho : Flat O) (hs : tsupport f ⊆ O) (hx : x ∈ O) :
    periodize 1 f x = f x := by
  have he (n : Lattice) (hn : n ≠ 0) : f (x + shift 1 n) = 0 := by
    by_contra hh
    have hi := ho.inj (hs (subset_tsupport _ hh)) hx (toTorus_shift x n)
    exact hn (Periodization.shift_index_zero_of_norm_lt zero_lt_one _
      (by rw [add_eq_left.mp hi,norm_zero]; norm_num))
  rw [periodize,finsum_eq_single _ 0 he]
  rw [show shift 1 0 = 0 by simp [shift],add_zero]

def wrap (h : Supported O u) : SmoothField :=
  ⟨periodizeVector 1 u,LocalCoreTransport.periodizeVector_contDiff_of_compact
    zero_lt_one h.compact h.smooth,periodizeVector_shift 1 u⟩

theorem wrap_sol (h : Supported O u) : wrap h ∈ solenoidalFields := by
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport u) from h.compact).exists_bound_of_continuousOn
    continuousOn_id
  exact VortexTransport.divergence_periodizeVector_zero zero_lt_one h.smooth
    (fun p hp => hM p (subset_tsupport _ hp)) h.sol

theorem wrap_mean (h : Supported O u) : physicalMean (wrap h) = 0 :=
  (PhysicalMean.physicalMean_zero_iff 0 _ (smooth (wrap h)) (periodic _)).mpr
    (ActuatorMean.planarSobolev_mean_zero_of_compact_solenoidal_periodize 0 (wrap h) u
      (smooth _) (periodic _) h.smooth h.compact h.sol rfl)

theorem wrap_support (h : Supported O u) : tsupport (onTorus (wrap h)) ⊆ toTorus '' tsupport u := by
  apply closure_minimal _ ((show IsCompact (tsupport u) from h.compact).image toTorus_continuous).isClosed
  intro y hy
  obtain ⟨x,rfl⟩ := toTorus_surjective y
  by_contra hx
  exact hy (ActuatorLocalization.periodizeVector_eq_zero_of_notMem_image u _ Subset.rfl x hx)

theorem Flat.rep (ho : Flat O) (h : Supported O u) : Represents O u (wrap h) := by
  refine ⟨?_,(wrap_support h).trans (image_mono h.inside)⟩
  intro x hx
  have h₁ : tsupport (fun y => (u y).1) ⊆ O := (closure_mono
    (show Function.support (fun y => (u y).1) ⊆ Function.support u from
      fun _ hy he => hy (by simp [he]))).trans h.inside
  have h₂ : tsupport (fun y => (u y).2) ⊆ O := (closure_mono
    (show Function.support (fun y => (u y).2) ⊆ Function.support u from
      fun _ hy he => hy (by simp [he]))).trans h.inside
  exact Prod.ext (ho.periodize_eq h₁ hx) (ho.periodize_eq h₂ hx)

end Planar.TorusCriterion
