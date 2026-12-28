module
public import SingleControl.HeightTopologyCriteria
public import SingleControl.Theorems.PacketSaturation
public import SingleControl.GeneralTraceEndpoint

/-! # Exact local observations in the reflection criterion

The compact selector uses only the target. The separate control attaining
the exact values of the observations may depend on both data.
-/

@[expose] public noncomputable section
namespace SingleControl.Theorems
open Set Filter MeasureTheory LocalizedBoundary LocalizedBoundary.Spatial
open Planar.ArcControl SingleControl.Reflection SingleControl.JointWall
open scoped Topology ContDiff InnerProductSpace

variable {Ω Γ : Set Plane} {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ}

/-- The family part of Theorem 7.1(iii), with a common error margin. -/
def Uniform (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ R : ℝ, 0 < R → ∀ V : Set (X Ω), V.Nonempty → IsCompact V →
    ∀ B : Set (Reset.Drive Ω T), B.Nonempty → IsCompact B →
    ∃ α : V → ℝ → ℝ, Wall.Family V T b ζ α ∧ ∃ γ < ε,
      ∀ x ∈ Solenoidal Ω, ‖x‖ ≤ R → ∀ f ∈ B, ∀ F : ℝ → H Ω,
        ⇑f =ᵐ[volume.restrict (Ioo 0 T)] F →
        ∀ v : V, ∃ y : X Ω, Wall.Ends p φ ν T x F (α v) y ∧ ‖y - v.val‖ ≤ γ

/-- Exact values in the specified domain of an arbitrary local C¹ submersion. -/
def WallMatching (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  ∀ ν T b ε ζ : ℝ, 0 < ν → 0 ≤ b → b < T → 0 < ε → 0 < ζ →
    ∀ x ∈ Solenoidal Ω, ∀ F : ℝ → H Ω, MemLp F 2 (volume.restrict (Ioo 0 T)) →
    ∀ k : ℕ, 1 ≤ k → ∀ (G : X Ω → EuclideanSpace ℝ (Fin k)) (v : X Ω)
      (U : Set (X Ω)), U ∈ 𝓝 v → ContDiffOn ℝ 1 G U →
      Function.Surjective (fderiv ℝ G v) →
    ∃ (α : ℝ → ℝ) (u : Wall.Motion p φ ν T F α) (y : X Ω),
      ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Ioo b T ∧
      (∫ t in (0:ℝ)..T, α t) = 0 ∧
      sSup ((fun t => |∫ s in (0:ℝ)..t, α s|) '' Icc 0 T) < ζ ∧
      u.U 0 = x ∧ u.U T = val Ω y ∧ y ∈ U ∧ ‖y-v‖ < ε ∧ G y = G v

def Steering (p : Densities c) (φ : ℝ → ℝ) : Prop :=
  Uniform p φ ∧ WallMatching p φ

theorem steering_of_local {dom : Domain Ω Γ} (h : LocalSaturation dom p φ)
    (ht : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) : Steering p φ := by
  refine ⟨(h.steering ht ho).2, ?_⟩
  obtain ⟨Y,hY,hl⟩ := h.local_traces
  obtain ⟨r,_,hr⟩ := ho
  have hn : ∃ y, φ y ≠ 0 := ⟨r,left_ne_zero_of_mul hr⟩
  intro ν T b ε ζ hν hb hT hε hζ x hx F hF k _ G v U hU hG hs
  exact GeneralTrace.nonlinear hY ht hn hl hν hb hT hε hζ hx hF G v hU hG hs

/-- The nonzero row given by pairing with K1 is onto in dimension one. -/
theorem onto_pair (v : X Ω) (hn : val Ω v ≠ 0) :
    Function.Surjective ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).comp
      ((innerSL ℝ (val Ω v)).comp (val Ω))) := by
  intro y
  refine ⟨(y 0 / ⟪val Ω v, val Ω v⟫_ℝ) • v, ?_⟩
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, map_smul]
  have he := (real_inner_self_pos.mpr hn).ne'
  simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact div_mul_cancel₀ _ (by simpa using he)

/-- Use the observation itself, without assuming a separate linear assertion. -/
theorem WallMatching.from_rest (h : WallMatching p φ) (dom : Domain Ω Γ) :
    FromRest dom p φ := by
  let z := val Ω (Wall.KOne dom)
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L := (ContinuousLinearMap.toSpanSingleton ℝ e).comp ((innerSL ℝ z).comp (val Ω))
  have hL : Function.Surjective (fderiv ℝ L (Wall.KOne dom)) := by
    rw [L.hasFDerivAt.fderiv]
    exact onto_pair (Wall.KOne dom) (Wall.KOne_ne_zero dom)
  obtain ⟨α, u, y, ha, hc, hs, hz, _, h₀, hT, _, _, hy⟩ :=
    h 1 1 0 1 1 one_pos le_rfl one_pos one_pos one_pos 0 (Solenoidal Ω).zero_mem 0
      MemLp.zero 1 le_rfl L (Wall.KOne dom) univ univ_mem L.contDiff.contDiffOn hL
  have he : ⟪u.U 1,z⟫_ℝ = ⟪z,z⟫_ℝ := by
    rw [hT,real_inner_comm]
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hy
    simpa [L,e,ContinuousLinearMap.comp_apply,innerSL_apply_apply,z] using heq
  exact ⟨1,1,one_pos,one_pos,α,u,ha,hc,hs,hz,h₀,he.symm ▸
    (real_inner_self_pos.mpr (Wall.KOne_ne_zero dom)).ne'⟩

/-- Theorem 7.1, with (iii) in the C¹ form and all four assertions at
the same domain, densities and trace. -/
theorem theorem_7_1 (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ) (ho : Inlet.Overlap p φ) :
    (NoReflection p φ ↔ LocalSaturation dom p φ) ∧
    (NoReflection p φ ↔ Steering p φ) ∧ (NoReflection p φ ↔ FromRest dom p φ) := by
  have local_of := Tied.saturation_by_packets dom hφ ho
  have steer (hn : NoReflection p φ) := steering_of_local (local_of hn) hφ ho
  exact ⟨⟨local_of,fun h => h.noReflection hφ ho⟩,
    ⟨steer,fun hs => (hs.2.from_rest dom).noReflection hφ⟩,
    ⟨fun hn => (steer hn).2.from_rest dom,fun h => h.noReflection hφ⟩⟩

theorem linear_of_steering (dom : Domain Ω Γ) (ht : Inlet.Trace c φ)
    (ho : Inlet.Overlap p φ) (h : Steering p φ) : Wall.Controls p φ :=
  ((reflection_criterion dom ht ho).2.1.mp ((theorem_7_1 dom ht ho).2.1.mpr h)).1

theorem inlet_test (dom : Domain Ω Γ) (ht : Inlet.Trace c φ) (h : Inlet.InletTest p φ) :
    LocalSaturation dom p φ ∧ Steering p φ := by
  have hn := noReflection_of_test ht h
  have hc := theorem_7_1 dom ht h.1
  exact ⟨hc.1.mp hn,hc.2.1.mp hn⟩

/-- A nonzero integral excludes the obstructing reflection at every outlet. -/
theorem moment_controls (dom : Domain Ω Γ) (ht : Inlet.Trace c φ)
    (h : Inlet.moment p φ ≠ 0) : LocalSaturation dom p φ ∧ Steering p φ :=
  inlet_test dom ht (Inlet.test_of_moment ht h)

/-- Theorem 2.2 via the diagonal moment computation and Theorem 7.1. -/
theorem theorem_2_2 (Ω Γ : Set Plane) (dom : Domain Ω Γ) (c : Arcs Ω Γ) (p : Densities c) :
    WallMatching p p.u :=
  (moment_controls dom (Inlet.inlet_trace p) (Inlet.diagonal_neg p).ne).2.2

end SingleControl.Theorems
