module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Finite visiting words and return loops

A finite list of homeomorphisms defines a word. Reversing the list and
inverting each letter gives the return. The topological argument assumes
local accessibility. In a normed coordinate space the inverse function
theorem supplies this from an invertible strict derivative. Applications
to flows must establish that derivative for the chosen generators.
-/

open Set Filter
open scoped Topology

namespace FlowAnalysis.VisitingLoops

variable {X I : Type*} [TopologicalSpace X]

/-- A signed letter allows either a generator or its inverse. -/
abbrev Letter (I : Type*) := I × Bool

/-- `true` denotes the forward generator, `false` its inverse. -/
def letterHomeomorph (g : I → X ≃ₜ X) (a : Letter I) : X ≃ₜ X :=
  if a.2 then g a.1 else (g a.1).symm

/-- Change the sign of a letter. -/
def inverseLetter (a : Letter I) : Letter I := (a.1, !a.2)

@[simp] theorem inverseLetter_inverse (a : Letter I) :
    inverseLetter (inverseLetter a) = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

@[simp] theorem inverseLetter_homeomorph (g : I → X ≃ₜ X) (a : Letter I) :
    letterHomeomorph g (inverseLetter a) = (letterHomeomorph g a).symm := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [letterHomeomorph, inverseLetter]

/-- A chronological word: the first letter acts first. -/
def wordHomeomorph (g : I → X ≃ₜ X) : List (Letter I) → X ≃ₜ X
  | [] => Homeomorph.refl X
  | a :: w => (letterHomeomorph g a).trans (wordHomeomorph g w)

@[simp] theorem wordHomeomorph_nil (g : I → X ≃ₜ X) :
    wordHomeomorph g [] = Homeomorph.refl X := rfl

@[simp] theorem wordHomeomorph_cons_apply (g : I → X ≃ₜ X)
    (a : Letter I) (w : List (Letter I)) (x : X) :
    wordHomeomorph g (a :: w) x = wordHomeomorph g w (letterHomeomorph g a x) := rfl

theorem wordHomeomorph_append (g : I → X ≃ₜ X) (w v : List (Letter I)) :
    wordHomeomorph g (w ++ v) = (wordHomeomorph g w).trans (wordHomeomorph g v) := by
  induction w with
  | nil => ext x; rfl
  | cons a w ih =>
    ext x
    simp only [List.cons_append, wordHomeomorph_cons_apply, ih, Homeomorph.trans_apply]

@[simp] theorem wordHomeomorph_append_apply (g : I → X ≃ₜ X)
    (w v : List (Letter I)) (x : X) :
    wordHomeomorph g (w ++ v) x = wordHomeomorph g v (wordHomeomorph g w x) := by
  rw [wordHomeomorph_append]
  rfl

/-- Undo the factors in reverse chronological order. -/
def inverseWord (w : List (Letter I)) : List (Letter I) :=
  w.reverse.map inverseLetter

@[simp] theorem inverseWord_nil : inverseWord ([] : List (Letter I)) = [] := rfl

theorem inverseWord_cons (a : Letter I) (w : List (Letter I)) :
    inverseWord (a :: w) = inverseWord w ++ [inverseLetter a] := by
  simp [inverseWord]

theorem inverseWord_homeomorph (g : I → X ≃ₜ X) (w : List (Letter I)) :
    wordHomeomorph g (inverseWord w) = (wordHomeomorph g w).symm := by
  induction w with
  | nil => ext x; rfl
  | cons a w ih =>
    ext x
    simp [inverseWord_cons, wordHomeomorph_append, wordHomeomorph, ih]

@[simp] theorem inverseWord_apply_word (g : I → X ≃ₜ X)
    (w : List (Letter I)) (x : X) :
    wordHomeomorph g (inverseWord w) (wordHomeomorph g w x) = x := by
  rw [inverseWord_homeomorph]
  exact (wordHomeomorph g w).symm_apply_apply x

/-- A visiting word followed by its exact inverse. -/
def returnLoop (w : List (Letter I)) : List (Letter I) := w ++ inverseWord w

@[simp] theorem returnLoop_homeomorph (g : I → X ≃ₜ X) (w : List (Letter I)) :
    wordHomeomorph g (returnLoop w) = Homeomorph.refl X := by
  ext x
  simp [returnLoop]

/-- Concatenate any finite list of these return loops. -/
def concatenateLoops (words : List (List (Letter I))) : List (Letter I) :=
  (words.map returnLoop).flatten

@[simp] theorem concatenateLoops_nil :
    concatenateLoops ([] : List (List (Letter I))) = [] := rfl

theorem concatenateLoops_cons (w : List (Letter I)) (words : List (List (Letter I))) :
    concatenateLoops (w :: words) = returnLoop w ++ concatenateLoops words := rfl

@[simp] theorem concatenateLoops_homeomorph (g : I → X ≃ₜ X)
    (words : List (List (Letter I))) :
    wordHomeomorph g (concatenateLoops words) = Homeomorph.refl X := by
  induction words with
  | nil => rfl
  | cons w words ih =>
    ext x
    simp only [concatenateLoops_cons, wordHomeomorph_append_apply,
      returnLoop_homeomorph, ih, Homeomorph.refl_apply]
    rfl

/-- Earlier completed loops have not relabeled any particle. -/
theorem visit_after_loops (g : I → X ≃ₜ X)
    (earlier : List (List (Letter I))) (w : List (Letter I)) (x : X) :
    wordHomeomorph g (concatenateLoops earlier ++ w) x = wordHomeomorph g w x := by
  simp

/-- Reachability by an actual finite signed word. -/
def Reachable (g : I → X ≃ₜ X) (x y : X) : Prop :=
  ∃ w : List (Letter I), wordHomeomorph g w x = y

/-- The orbit under finite words, including the empty word. -/
def orbit (g : I → X ≃ₜ X) (x : X) : Set X := {y | Reachable g x y}

theorem reachable_refl (g : I → X ≃ₜ X) (x : X) : Reachable g x x :=
  ⟨[], rfl⟩

theorem reachable_symm {g : I → X ≃ₜ X} {x y : X}
    (h : Reachable g x y) : Reachable g y x := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨inverseWord w, inverseWord_apply_word g w x⟩

theorem reachable_trans {g : I → X ≃ₜ X} {x y z : X}
    (hxy : Reachable g x y) (hyz : Reachable g y z) : Reachable g x z := by
  obtain ⟨w, hw⟩ := hxy
  obtain ⟨v, hv⟩ := hyz
  exact ⟨w ++ v, by rw [wordHomeomorph_append_apply, hw, hv]⟩

theorem orbit_eq_of_reachable {g : I → X ≃ₜ X} {x y : X}
    (hxy : Reachable g x y) : orbit g x = orbit g y := by
  ext z
  constructor
  · exact fun hxz => reachable_trans (reachable_symm hxy) hxz
  · exact fun hyz => reachable_trans hxy hyz

/-- Local accessibility suffices to make every orbit open. -/
theorem isOpen_orbit (g : I → X ≃ₜ X)
    (hlocal : ∀ x, orbit g x ∈ 𝓝 x) (x : X) : IsOpen (orbit g x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  rw [orbit_eq_of_reachable hy]
  exact hlocal y

/-- Complements of orbits are open as well; no global conclusion is assumed. -/
theorem isOpen_compl_orbit (g : I → X ≃ₜ X)
    (hlocal : ∀ x, orbit g x ∈ 𝓝 x) (x : X) : IsOpen (orbit g x)ᶜ := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply Filter.mem_of_superset (hlocal y)
  intro z hyz hxz
  exact hy (reachable_trans hxz (reachable_symm hyz))

/-- Connectedness upgrades local accessibility to global finite-word reachability. -/
theorem reachable_of_local_accessibility [PreconnectedSpace X]
    (g : I → X ≃ₜ X) (hlocal : ∀ x, orbit g x ∈ 𝓝 x) (x y : X) :
    Reachable g x y := by
  have hc : IsClopen (orbit g x) :=
    ⟨isOpen_compl_iff.mp (isOpen_compl_orbit g hlocal x), isOpen_orbit g hlocal x⟩
  have heq : orbit g x = univ := hc.eq_univ ⟨x, reachable_refl g x⟩
  have : y ∈ orbit g x := by rw [heq]; trivial
  exact this

/-- The finite cover is selected from all actual words by compactness. -/
theorem exists_finite_visiting_words [CompactSpace X] [PreconnectedSpace X]
    (g : I → X ≃ₜ X) (hlocal : ∀ x, orbit g x ∈ 𝓝 x)
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ words : Finset (List (Letter I)),
      ∀ x, ∃ w ∈ words, wordHomeomorph g w x ∈ O := by
  classical
  let U : List (Letter I) → Set X := fun w => (wordHomeomorph g w) ⁻¹' O
  have hopen : ∀ w, IsOpen (U w) := fun w =>
    hO.preimage (wordHomeomorph g w).continuous
  have hcover : (univ : Set X) ⊆ ⋃ w, U w := by
    intro x _
    obtain ⟨y, hy⟩ := hne
    obtain ⟨w, hw⟩ := reachable_of_local_accessibility g hlocal x y
    exact mem_iUnion.mpr ⟨w, by change wordHomeomorph g w x ∈ O; rw [hw]; exact hy⟩
  obtain ⟨words, hwords⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨words, fun x => ?_⟩
  obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp (hwords (mem_univ x))
  exact ⟨w, hw, hx⟩

/-- A finite list of visiting words, with identity endpoint and unchanged labels
after every earlier list of completed loops.  Each chosen word may therefore
be assigned its own idle visiting interval in a time realization. -/
theorem exists_visiting_return_loops [CompactSpace X] [PreconnectedSpace X]
    (g : I → X ≃ₜ X) (hlocal : ∀ x, orbit g x ∈ 𝓝 x)
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ words : List (List (Letter I)),
      (∀ x, ∃ w ∈ words, wordHomeomorph g w x ∈ O) ∧
      wordHomeomorph g (concatenateLoops words) = Homeomorph.refl X ∧
      ∀ earlier w x, wordHomeomorph g (concatenateLoops earlier ++ w) x =
        wordHomeomorph g w x := by
  classical
  obtain ⟨words, hwords⟩ := exists_finite_visiting_words g hlocal O hO hne
  refine ⟨words.toList, ?_, concatenateLoops_homeomorph g _, visit_after_loops g⟩
  intro x
  obtain ⟨w, hw, hx⟩ := hwords x
  exact ⟨w, by simpa using hw, hx⟩

section InverseFunctionTheorem

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inverse function theorem supplies a neighborhood inside an orbit
when the parameter map consists of reachable points and has invertible
strict derivative.  The parameter domain may be a coordinate space. -/
theorem orbit_mem_nhds_of_invertible_strict_derivative
    (g : I → F ≃ₜ F) (x : F) (f : E → F) (a : E) (L : E ≃L[ℝ] F)
    (hderiv : HasStrictFDerivAt f (L : E →L[ℝ] F) a)
    (hbase : f a = x) (hreachable : ∀ z, Reachable g x (f z)) :
    orbit g x ∈ 𝓝 x := by
  have hmem : orbit g x ∈ Filter.map f (𝓝 a) := by
    change f ⁻¹' orbit g x ∈ 𝓝 a
    have hall : f ⁻¹' orbit g x = univ := Set.eq_univ_iff_forall.mpr hreachable
    rw [hall]
    exact Filter.univ_mem
  rwa [hderiv.map_nhds_eq_of_equiv, hbase] at hmem

/-- The chart version applies to a torus or other manifold.  Only a local
chart is required; the endpoint map need not remain in that chart for all
parameter values.  Its continuity puts nearby endpoints in the chart.
The inverse function theorem is applied to its coordinate expression. -/
theorem orbit_mem_nhds_of_chart_strict_derivative
    (g : I → X ≃ₜ X) (x : X) (chart : OpenPartialHomeomorph X F)
    (hx : x ∈ chart.source) (f : E → X) (a : E) (L : E ≃L[ℝ] F)
    (hcontinuous : ContinuousAt f a)
    (hderiv : HasStrictFDerivAt (fun z => chart (f z)) (L : E →L[ℝ] F) a)
    (hbase : f a = x) (hreachable : ∀ z, Reachable g x (f z)) :
    orbit g x ∈ 𝓝 x := by
  have hsource : ∀ᶠ z in 𝓝 a, f z ∈ chart.source :=
    hcontinuous (chart.open_source.mem_nhds (by simpa [hbase] using hx))
  have hcoord : chart.symm ⁻¹' orbit g x ∈ Filter.map (fun z => chart (f z)) (𝓝 a) := by
    change (fun z => chart (f z)) ⁻¹' (chart.symm ⁻¹' orbit g x) ∈ 𝓝 a
    filter_upwards [hsource] with z hz
    change Reachable g x (chart.symm (chart (f z)))
    rw [chart.left_inv hz]
    exact hreachable z
  rw [hderiv.map_nhds_eq_of_equiv, hbase] at hcoord
  have horbit : orbit g x ∈ Filter.map chart.symm (𝓝 (chart x)) := hcoord
  rwa [chart.symm_map_nhds_eq hx] at horbit

/-- A continuously differentiable coordinate endpoint map and its ordinary
invertible derivative provide the strict derivative needed above. -/
theorem orbit_mem_nhds_of_chart_C1
    (g : I → X ≃ₜ X) (x : X) (chart : OpenPartialHomeomorph X F)
    (hx : x ∈ chart.source) (f : E → X) (a : E) (L : E ≃L[ℝ] F)
    (hcontinuous : ContinuousAt f a)
    (hC1 : ContDiffAt ℝ 1 (fun z => chart (f z)) a)
    (hderiv : HasFDerivAt (fun z => chart (f z)) (L : E →L[ℝ] F) a)
    (hbase : f a = x) (hreachable : ∀ z, Reachable g x (f z)) :
    orbit g x ∈ 𝓝 x := by
  exact orbit_mem_nhds_of_chart_strict_derivative g x chart hx f a L hcontinuous
    (hC1.hasStrictFDerivAt' hderiv (by norm_num)) hbase hreachable

/-- A complete finite-cover conclusion with only local coordinate-map data
as accessibility input.  The global orbit and cover conclusions are proved,
not included among the hypotheses. -/
theorem exists_finite_visiting_words_of_charts [CompactSpace X] [PreconnectedSpace X]
    (g : I → X ≃ₜ X)
    (chart : X → OpenPartialHomeomorph X F) (f : X → E → X)
    (a : X → E) (L : X → E ≃L[ℝ] F)
    (hchart : ∀ x, x ∈ (chart x).source)
    (hcontinuous : ∀ x, ContinuousAt (f x) (a x))
    (hC1 : ∀ x, ContDiffAt ℝ 1 (fun z => chart x (f x z)) (a x))
    (hderiv : ∀ x, HasFDerivAt (fun z => chart x (f x z))
      (L x : E →L[ℝ] F) (a x))
    (hbase : ∀ x, f x (a x) = x)
    (hreachable : ∀ x z, Reachable g x (f x z))
    (O : Set X) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ words : Finset (List (Letter I)),
      ∀ x, ∃ w ∈ words, wordHomeomorph g w x ∈ O := by
  apply exists_finite_visiting_words g _ O hO hne
  intro x
  exact orbit_mem_nhds_of_chart_C1 g x (chart x) (hchart x) (f x) (a x) (L x)
    (hcontinuous x) (hC1 x) (hderiv x) (hbase x) (hreachable x)

end InverseFunctionTheorem

end FlowAnalysis.VisitingLoops
