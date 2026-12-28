module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Linearised.Torus.Biot
public import Planar.Linearised.Torus.Lift
public import Planar.Linearised.Torus.SobolevDescent
public import Planar.Linearised.Torus.General
public import Planar.Linearised.Compatibility

/-! # One physical solution at every Sobolev order

The real Fourier model stores a pair of scalars. The transport acts
componentwise, and inverse curl uses only the first component. We compare
the entire Volterra solution both to the physical scalar and to every
lower Sobolev order. The data and source are actual real scalar classes.
-/

@[expose] public noncomputable section
namespace Planar.Linearised.Periodic.Operators

open Set MeasureTheory FlowAnalysis ControlFoundations.Registry
open RealSmoothSobolev (Space)
open RealSobolevScale (lower)
variable {S : ℝ} {Y : ℝ → C(Torus,Plane)} (A : Operators S Y)
local notation "I" => Time S
set_option maxHeartbeats 850000

def transport (m : ℕ) : Kernel S (Space m) :=
  A.aux.spatial A.flow.time (clock S) m

theorem transport_laws (m : ℕ) : (A.transport m).Transport :=
  A.aux.spatial_laws A.flow.time (clock S) m

theorem transport_scalar (m : ℕ) (t s : I) (v : Space m) :
    scalar m ((A.transport m).op t s v) = A.flow.transport.op t s (scalar m v) :=
  A.aux.scalar_transport A.flow.time (clock S) m A.flow A.agrees t s v

theorem transport_lower (m n : ℕ) (h : m ≤ n) (t s : I) (v : Space n) :
    lower m n h ((A.transport n).op t s v) = (A.transport m).op t s (lower m n h v) := by
  apply physical_injective m
  rw [physical_lower]
  ext1 i
  apply Lp.ext
  have he := A.aux.spatial_formula A.flow.time (clock S) m A.flow A.agrees t s
    (lower m n h v) i
  rw [physical_lower] at he
  exact (A.aux.spatial_formula A.flow.time (clock S) n A.flow A.agrees t s v i).trans he.symm

theorem correction_lower (m n : ℕ) (h : m ≤ n) (t : I) (v : Space n) :
    lower m n h ((correction A.path n).op t v) =
      (correction A.path m).op t (lower m n h v) := by
  apply physical_injective m
  rw [physical_lower,correction_physical,correction_physical,scalar_lower]

variable {w : Scalar} {g : C(Time S,Scalar)}

/-- A continuous Sobolev lift on the whole time square. -/
def higher (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g) : C(I × I,Space m) :=
  (A.transport m).run (correction A.path m) hw.up hg.up

theorem higher_mild (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g) (s : I) :
    (A.transport m).Mild (correction A.path m) hw.up hg.up s
      (fun t => A.higher m hw hg (s,t)) :=
  (A.transport m).equation_A_17 _ _ _ _

theorem higher_scalar (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g) (s t : I) :
    scalar m (A.higher m hw hg (s,t)) = A.solution w g (s,t) :=
  Kernel.map_run (A.transport m) A.flow.transport (correction A.path m)
    (perturbation A.path) (scalar m) (A.transport_scalar m) (correction_scalar A.path m)
    hw.up w hg.up g hw.scalar_up (fun r => (hg.1 r).scalar_up) s t

theorem higher_lower (m n : ℕ) (h : m ≤ n)
    (hw : Regular m w) (hg : ContinuousHs m g)
    (hw' : Regular n w) (hg' : ContinuousHs n g) (s t : I) :
    lower m n h (A.higher n hw' hg' (s,t)) = A.higher m hw hg (s,t) := by
  apply Kernel.map_run (A.transport n) (A.transport m)
    (correction A.path n) (correction A.path m) (lower m n h)
    (A.transport_lower m n h) (A.correction_lower m n h)
  · apply physical_injective m
    rw [physical_lower,hw'.physical_up,hw.physical_up]
  · intro r
    apply physical_injective m
    exact (physical_lower m n h (hg'.1 r).up).trans
      ((hg'.1 r).physical_up.trans (hg.1 r).physical_up.symm)

theorem solution_continuousHs (m : ℕ) (hw : Regular m w) (hg : ContinuousHs m g) :
    ContinuousHs m (A.solution w g) :=
  continuousHs_of_lift (A.higher m hw hg) fun p => A.higher_scalar m hw hg p.1 p.2

theorem transport_continuousHs (m : ℕ) (hw : Regular m w) :
    ContinuousHs m (fun p : I × I => A.flow.transport.op p.1 p.2 w) :=
  continuousHs_of_lift
    (⟨_,(A.transport m).strong.comp (continuous_id.prodMk (continuous_const (y := hw.up)))⟩ :
      C(I × I, Space m))
    (fun p => (A.transport_scalar m p.1 p.2 hw.up).trans
      (congrArg (A.flow.transport.op p.1 p.2) hw.scalar_up))

theorem correction_continuousHs (m : ℕ) (hw : Regular m w) :
    ContinuousHs m (fun t => (perturbation A.path).op t w) :=
  continuousHs_of_lift
    (⟨_,(correction A.path m).strong.comp (continuous_id.prodMk (continuous_const (y := hw.up)))⟩ :
      C(I,Space m))
    (fun t => (correction_scalar A.path m t hw.up).trans
      (congrArg ((perturbation A.path).op t) hw.scalar_up))

end Planar.Linearised.Periodic.Operators
