module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import FlowAnalysis.MathlibImports

@[expose] public section

/-!
# Available increments for an abstract evolution

We prove closure of the available increments under limits and finite
composition, then identify the kernel in the separation argument.
`Reachability` assumes regularity and concatenation explicitly. Applying
the result to a flow requires a solution operator with these properties.
-/

namespace FlowAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Endpoint reachability with an explicitly specified linear class of smooth
states. Every field of this structure is an explicit hypothesis, not an axiom. -/
structure Reachability (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  smooth : Submodule ℝ V
  reaches : ℝ → V → V → Prop
  smooth_end : ∀ {t v w}, v ∈ smooth → reaches t v w → w ∈ smooth
  concatenate : ∀ {t₁ t₂ v w z}, reaches t₁ v w → reaches t₂ w z →
    reaches (t₁ + t₂) v z
  short_idle : ∀ v ∈ smooth, ∀ ε > 0, ∀ τ > 0,
    ∃ t, 0 < t ∧ t < τ ∧ ∃ w, reaches t v w ∧ ‖w - v‖ < ε

namespace Reachability

variable (S : Reachability V)

/-- The available-increment definition, with the quantifiers over
smooth starting states, both signs, accuracy, and a strictly positive time. -/
def Available (h : V) : Prop :=
  ∀ v ∈ S.smooth, ∀ a : ℝ, ∀ ε > 0, ∀ τ > 0,
    ∃ t, 0 < t ∧ t < τ ∧ ∃ w,
      S.reaches t v w ∧ ‖w - (v + a • h)‖ < ε

theorem available_zero : S.Available 0 := by
  intro v hv a ε hε τ hτ
  simpa using S.short_idle v hv ε hε τ hτ

theorem available_smul {h : V} (hh : S.Available h) (c : ℝ) :
    S.Available (c • h) := by
  intro v hv a ε hε τ hτ
  simpa only [smul_smul] using hh v hv (a * c) ε hε τ hτ

/-- Addition uses availability at the ACTUAL intermediate endpoint; the
directions themselves need not belong to the smooth-state submodule. -/
theorem available_add {h k : V} (hh : S.Available h) (hk : S.Available k) :
    S.Available (h + k) := by
  intro v hv a ε hε τ hτ
  obtain ⟨t₁, ht₁, hτ₁, w₁, hr₁, he₁⟩ :=
    hh v hv a (ε / 2) (by positivity) (τ / 2) (by positivity)
  obtain ⟨t₂, ht₂, hτ₂, w₂, hr₂, he₂⟩ :=
    hk w₁ (S.smooth_end hv hr₁) a (ε / 2) (by positivity)
      (τ / 2) (by positivity)
  refine ⟨t₁ + t₂, by positivity, by linarith, w₂,
    S.concatenate hr₁ hr₂, ?_⟩
  have heq : w₂ - (v + a • (h + k)) =
      (w₂ - (w₁ + a • k)) + (w₁ - (v + a • h)) := by
    simp only [smul_add]
    abel
  rw [heq]
  calc
    ‖(w₂ - (w₁ + a • k)) + (w₁ - (v + a • h))‖
      ≤ ‖w₂ - (w₁ + a • k)‖ + ‖w₁ - (v + a • h)‖ := norm_add_le _ _
    _ < ε := by linarith

/-- Closure is proved in the norm topology, rather than in a weak or
distributional topology. -/
theorem available_of_mem_closure {h : V}
    (hh : h ∈ closure {k : V | S.Available k}) : S.Available h := by
  intro v hv a ε hε τ hτ
  have ha : 0 < |a| + 1 := by positivity
  obtain ⟨k, hk, hdist⟩ := Metric.mem_closure_iff.mp hh
    (ε / 2 / (|a| + 1)) (by positivity)
  have hkdist : ‖k - h‖ < ε / 2 / (|a| + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hdist
  have hprod : (|a| + 1) * ‖k - h‖ < ε / 2 := by
    have := (lt_div_iff₀ ha).mp hkdist
    nlinarith
  have hsmall : ‖a • (k - h)‖ < ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (k - h)]
  obtain ⟨t, ht, htτ, w, hr, he⟩ := hk v hv a (ε / 2)
    (by positivity) τ hτ
  refine ⟨t, ht, htτ, w, hr, ?_⟩
  have heq : w - (v + a • h) = (w - (v + a • k)) + a • (k - h) := by
    simp only [smul_sub]
    abel
  rw [heq]
  calc
    ‖(w - (v + a • k)) + a • (k - h)‖
      ≤ ‖w - (v + a • k)‖ + ‖a • (k - h)‖ := norm_add_le _ _
    _ < ε := by linarith

theorem isClosed_available : IsClosed {h : V | S.Available h} := by
  apply isClosed_of_closure_subset
  intro h hh
  exact S.available_of_mem_closure hh

/-- A genuine real submodule, not a postulated closed linear space. -/
def availableSubmodule : Submodule ℝ V where
  carrier := {h | S.Available h}
  zero_mem' := S.available_zero
  add_mem' := fun hh hk => S.available_add hh hk
  smul_mem' := fun c _ hh => S.available_smul hh c

@[simp] theorem mem_availableSubmodule {h : V} :
    h ∈ S.availableSubmodule ↔ S.Available h := Iff.rfl

/-- An abstract conserved continuous linear momentum excludes increments
outside its kernel. Proving conservation for actual PDE solutions is separate. -/
theorem available_momentum_zero
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (momentum : V →L[ℝ] M)
    (conserved : ∀ {t v w}, S.reaches t v w → momentum w = momentum v)
    {h : V} (hh : S.Available h) : momentum h = 0 := by
  have hc : IsClosed {w : V | momentum w = 0} :=
    isClosed_eq momentum.continuous continuous_const
  have hm : h ∈ closure {w : V | momentum w = 0} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t, _, _, w, hr, he⟩ := hh 0 S.smooth.zero_mem 1 ε hε 1 (by norm_num)
    refine ⟨w, ?_, ?_⟩
    · simpa using conserved hr
    · simpa [dist_eq_norm, norm_sub_rev] using he
  simpa only [hc.closure_eq, Set.mem_ofPred_eq] using hm

/-- The logical implication from rapid connections between smooth states of
equal momentum to availability of smooth zero-momentum directions. The rapid
connection is a visible hypothesis; this is not its PDE proof. -/
theorem available_of_rapid_connection
    {M : Type*} [AddCommGroup M] [Module ℝ M]
    (momentum : V →ₗ[ℝ] M)
    (rapid : ∀ v ∈ S.smooth, ∀ w ∈ S.smooth,
      momentum v = momentum w → ∀ ε > 0, ∀ τ > 0,
      ∃ t, 0 < t ∧ t < τ ∧ ∃ y, S.reaches t v y ∧ ‖y - w‖ < ε)
    {h : V} (hs : h ∈ S.smooth) (hm : momentum h = 0) :
    S.Available h := by
  intro v hv a ε hε τ hτ
  exact rapid v hv (v + a • h) (S.smooth.add_mem hv (S.smooth.smul_mem a hs))
    (by simp [map_add, map_smul, hm]) ε hε τ hτ

/-- A general operation with nominal duration `a`; arbitrary small positive
time overhead and endpoint error are allowed. This records precisely the
finite-word approximation before final-time padding. -/
def Implements (F : V → V) (a : ℝ) : Prop :=
  ∀ v ∈ S.smooth, ∀ ε > 0, ∀ τ > 0,
    ∃ t, a ≤ t ∧ t < a + τ ∧ ∃ w,
      S.reaches t v w ∧ ‖w - F v‖ < ε

theorem implements_translation {h : V} (hh : S.Available h) :
    S.Implements (fun v => v + h) 0 := by
  intro v hv ε hε τ hτ
  obtain ⟨t, ht, hτt, w, hr, he⟩ := hh v hv 1 ε hε τ hτ
  exact ⟨t, ht.le, by simpa using hτt, w, hr, by simpa using he⟩

/-- Composition follows from ordinary pointwise continuity of the ideal second
map. It requires no estimate uniform over a family of large physical controls. -/
theorem implements_comp {F G : V → V} {a b : ℝ}
    (hF : S.Implements F a) (hG : S.Implements G b)
    (hGc : Continuous G) : S.Implements (G ∘ F) (a + b) := by
  intro v hv ε hε τ hτ
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hGc.continuousAt)
    (ε / 2) (by positivity)
  obtain ⟨t₁, ht₁, hτ₁, w₁, hr₁, he₁⟩ :=
    hF v hv δ hδ (τ / 2) (by positivity)
  obtain ⟨t₂, ht₂, hτ₂, w₂, hr₂, he₂⟩ :=
    hG w₁ (S.smooth_end hv hr₁) (ε / 2) (by positivity)
      (τ / 2) (by positivity)
  refine ⟨t₁ + t₂, by linarith, by linarith, w₂,
    S.concatenate hr₁ hr₂, ?_⟩
  have hclose : ‖G w₁ - G (F v)‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hcont (by simpa only [dist_eq_norm] using he₁)
  change ‖w₂ - G (F v)‖ < ε
  calc
    ‖w₂ - G (F v)‖ ≤ ‖w₂ - G w₁‖ + ‖G w₁ - G (F v)‖ := by
      simpa only [dist_eq_norm] using dist_triangle w₂ (G w₁) (G (F v))
    _ < ε := by linarith

/-- A finite word applies its first operation first. -/
def wordMap : List ((V → V) × ℝ) → V → V
  | [] => id
  | op :: rest => wordMap rest ∘ op.1

/-- Sum of the nominal operation durations. -/
def wordTime : List ((V → V) × ℝ) → ℝ
  | [] => 0
  | op :: rest => op.2 + wordTime rest

omit [NormedSpace ℝ V] in
theorem continuous_wordMap (ops : List ((V → V) × ℝ))
    (hc : ∀ op ∈ ops, Continuous op.1) : Continuous (wordMap ops) := by
  induction ops with
  | nil => exact continuous_id
  | cons op rest ih =>
    exact (ih (fun q hq => hc q (by simp [hq]))).comp (hc op (by simp))

/-- Arbitrarily accurate implementation of an entire finite word, with an
arbitrarily small total overhead; the proof is genuine induction on the list. -/
theorem implements_word (ops : List ((V → V) × ℝ))
    (hop : ∀ op ∈ ops, S.Implements op.1 op.2 ∧ Continuous op.1) :
    S.Implements (wordMap ops) (wordTime ops) := by
  induction ops with
  | nil =>
    change S.Implements (fun v => v) 0
    simpa only [add_zero] using
      S.implements_translation S.available_zero
  | cons op rest ih =>
    have hrest : ∀ q ∈ rest, S.Implements q.1 q.2 ∧ Continuous q.1 :=
      fun q hq => hop q (by simp [hq])
    exact S.implements_comp (hop op (by simp)).1 (ih hrest)
      (continuous_wordMap rest (fun q hq => (hrest q hq).2))

/-- The scalar time calculation in the fixed-time replacement proposition. -/
theorem exact_time_padding (T ρ a : ℝ) (hρ : 0 < ρ)
    (ha : a < ρ / 2) :
    0 < ρ - a ∧ (T - ρ + a) + (ρ - a) = T := by
  constructor <;> linarith

end Reachability
end FlowAnalysis
