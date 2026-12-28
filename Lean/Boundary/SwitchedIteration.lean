module
public import Boundary.SwitchedScalar

/-!
# Iteration and affine dependence of the switched scalar

The geometry of the three arcs is fixed in displacement time for a given
mesh. We iterate the actual functions before passing to equivalence
classes. The parameter changes only the value assigned at the last entry,
so affine dependence holds at every spatial point.
-/

@[expose] public section

variable [spatialPair : LocalizedBoundary.GatePair]

noncomputable section
namespace LocalizedBoundary.Switched
open Set Filter MeasureTheory Spatial Characteristics

variable {Ω Γ : Set Plane} {c : Chart Ω Γ} {w₀ : Vorticity Ω}
  {M d t S : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E →ᵃ[ℝ] (Plane → ℝ)}

namespace Stage

variable (g : Stage Ω)

/-- A scalar particle keeps its current value unless it entered during
this cycle. At entry we read the frozen time and the displacement label. -/
def run (c : Chart Ω Γ) (d : ℝ) (w₀ : Vorticity Ω) (a : Plane → ℝ) :
    ℕ → Plane → ℝ
  | 0 => w₀
  | j+1 => g.step c a (j*d) (run c d w₀ a j)

theorem history (hΩ : MeasurableSet Ω) (w₀ : Vorticity Ω)
    {b : Plane → ℝ} (hb : Continuous b) (hm : 0 ≤ M)
    (h : ∀ t p, |value c b t p| ≤ M) (d : ℝ) (j : ℕ) :
    History w₀ M (g.run c d w₀ b j) := by
  induction j with
  | zero => exact History.start hΩ w₀ M
  | succ j ih => exact ih.advance g hb hm (h _)

theorem run_affine (c : Chart Ω Γ) (d : ℝ) (w₀ : Vorticity Ω)
    (a : E →ᵃ[ℝ] (Plane → ℝ)) (j : ℕ) (r : ℝ) (p q : E) (z : Plane) :
    g.run c d w₀ (a (r • p + q)) j z =
      r * (g.run c d w₀ (a p) j z - g.run c d w₀ (a 0) j z) + g.run c d w₀ (a q) j z := by
  induction j generalizing z with
  | zero => simp [run]
  | succ j ih =>
    by_cases hz : z ∈ g.old
    · obtain ⟨x,hx,rfl⟩ := hz
      simp only [run,g.on_old _ _ _ _ hx]
      exact ih x
    by_cases he : z ∈ g.R
    · have ha : a (r • p + q) = r • (a p - a 0) + a q := by
        have hp : a p = a.linear p + a 0 := by
          simpa [vadd_eq_add] using a.map_vadd (0:E) p
        simpa [vadd_eq_add,hp] using a.map_vadd q (r • p)
      simp only [run,g.on_new _ _ _ _ he,value,ha,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
        smul_eq_mul]
      ring
    simp [run,step,indicator_of_notMem hz,indicator_of_notMem he]

variable [IsFiniteMeasure (volume.restrict Ω)]

theorem run_memLp (hΩ : MeasurableSet Ω) (w₀ : Vorticity Ω)
    (ha : ∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
    (c : Chart Ω Γ) (d : ℝ) (j : ℕ) (q : E) :
    MemLp (g.run c d w₀ (a q) j) 2 (volume.restrict Ω) := by
  obtain ⟨M,hm,hv⟩ := value_bound c (ha q).1 (ha q).2
  exact (g.history hΩ w₀ (ha q).1 hm hv d j).mem hΩ

variable (hΩ : MeasurableSet Ω) (w₀ : Vorticity Ω)
  (ha : ∀ q : E, Continuous (a q) ∧ tsupport (a q) ⊆ Ioo 0 S ×ˢ Ioo (1/2) (3/4))
  (c : Chart Ω Γ) (d : ℝ) (j : ℕ)

def state (q : E) : Vorticity Ω :=
  (g.run_memLp hΩ w₀ ha c d j q).toLp _

theorem state_ae (q : E) :
    ⇑(g.state hΩ w₀ ha c d j q) =ᵐ[volume.restrict Ω] g.run c d w₀ (a q) j :=
  MemLp.coeFn_toLp _

theorem state_start (q : E) : g.state hΩ w₀ ha c d 0 q = w₀ :=
  Lp.ext (g.state_ae hΩ w₀ ha c d 0 q)

theorem state_affine (r : ℝ) (p q : E) :
    g.state hΩ w₀ ha c d j (r • p + q) =
      r • (g.state hΩ w₀ ha c d j p - g.state hΩ w₀ ha c d j 0) + g.state hΩ w₀ ha c d j q := by
  let U := g.state hΩ w₀ ha c d j
  have hu := g.state_ae hΩ w₀ ha c d j
  apply Lp.ext
  filter_upwards [hu (r • p + q),Lp.coeFn_add (r • (U p - U 0)) (U q),
    Lp.coeFn_smul r (U p - U 0),Lp.coeFn_sub (U p) (U 0),hu p,hu 0,hu q]
    with z hz h₁ h₂ h₃ hp h₀ hq
  dsimp only [U] at *
  rw [hz,h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,Pi.sub_apply,hp,h₀,hq,smul_eq_mul]
  exact g.run_affine c d w₀ a j r p q z

/-- The linear part is the difference of the solutions issued from the
same initial datum. No dependence assumption is made on the solution. -/
def family : E →ᵃ[ℝ] Vorticity Ω := by
  let U := g.state hΩ w₀ ha c d j
  let B : E →ₗ[ℝ] Vorticity Ω :=
    { toFun := fun p => U p - U 0
      map_add' := by
        intro p q
        have he : U (p+q) = U p - U 0 + U q := by
          simpa using g.state_affine hΩ w₀ ha c d j 1 p q
        rw [he]
        abel
      map_smul' := by
        intro r p
        have he : U (r • p) = r • (U p - U 0) + U 0 := by
          simpa using g.state_affine hΩ w₀ ha c d j r p 0
        rw [he,add_sub_cancel_right]
        rfl }
  exact AffineMap.mk' U B 0 (fun p => by simp [B,vsub_eq_sub,vadd_eq_add])

theorem family_apply (q : E) : g.family hΩ w₀ ha c d j q = g.state hΩ w₀ ha c d j q := rfl

end Stage
end LocalizedBoundary.Switched
