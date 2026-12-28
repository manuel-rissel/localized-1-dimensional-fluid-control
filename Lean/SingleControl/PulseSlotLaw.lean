module

public import SingleControl.PulseSlotTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lifted transport law almost everywhere on each enlarged slot
-/

@[expose] public noncomputable section
namespace SingleControl.Pulse.Cartesian.SlotEnergy
open Set Filter Topology MeasureTheory
open LocalizedBoundary LocalizedBoundary.Spatial SingleControl.Cone.Rough
open scoped InnerProductSpace

set_option maxHeartbeats 850000

variable {A Γ : Set Plane} {ι : Type*} [Fintype ι] {p : ι → Slot} {i : ι}
  {g T Δ t C M B R A₀ : ℝ} {dom : Domain (interior A) Γ}
  {Q : ι → ℝ → Scalar (interior A)} {W : ℝ → Scalar (interior A)}
  {L : ι → ℝ → H (interior A)} {a : ℝ → ℝ} {V H₀ D₀ : H (interior A)}
  {F P D : ℝ → H (interior A)} {u : Flow} {z ψ : Scalar (interior A)}

structure Material (dom : Domain (interior A) Γ) (p : ι → Slot) (T A₀ B M : ℝ)
    (W : ℝ → Scalar (interior A)) (Q : ι → ℝ → Scalar (interior A)) (V : H (interior A))
    (a : ℝ → ℝ) (F D P : ℝ → H (interior A)) (L : ι → ℝ → H (interior A))
    (z : Scalar (interior A)) (D₀ : H (interior A)) : Prop where
  physical : PhysicalBalance dom T p W Q (fun t => a t • V) V F D P L
  field : Wind V
  background : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume.restrict (interior A), ‖(a t • V : H (interior A)) x‖ ≤ M
  smooth : ContDiff ℝ (⊤ : ℕ∞) a
  amplitude : ∀ t ∈ Icc 0 T, |a t| ≤ A₀
  derivative : ∀ t ∈ Icc 0 T, |deriv a t| ≤ A₀
  lift : SmoothLift z D₀ B
  graph : ∀ᵐ t ∂time T, DirichletGraph (remainder p Q W t - a t • z)
    (D t - pulseField p L t - a t • D₀)
  diff : MemLp D 2 (time T)
  force : MemLp F 2 (time T)

def homGrad {Ω : Set Plane} (s : Slot) (L D : ℝ → H Ω)
    (a : ℝ → ℝ) (D₀ : H Ω) (t : ℝ) := diffusion s L D t - a t • D₀

def bodyLift {Ω : Set Plane} (F : ℝ → H Ω) (a : ℝ → ℝ) (D₀ : H Ω) (t : ℝ) :=
  turnField Ω (F t) - a t • D₀

omit [Fintype ι] in
theorem packet_kinetic (hq : TimePacket dom (p i).r C (p i).stop (Q i) u)
    (hr : (p i).r ≤ 1) (hc : 0 ≤ C) (t : ℝ) :
    ‖recover dom (extend (p i) (Q i) t)‖^2 ≤ C := by
  unfold extend
  by_cases ht : t ∈ Flux.times (p i).stop (p i).r
  · rw [indicator_of_mem ht]
    exact (hq.physical t ht).kinetic.trans (mul_le_of_le_one_right hc hr)
  rw [indicator_of_notMem ht,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact hc

theorem Material.local_law (d : Material dom p T A₀ B M W Q V a F D P L z D₀)
    (hs : Isolated p i g) (hp : Packed T Δ p)
    (hq : TimePacket dom (p i).r C (p i).stop (Q i) u)
    (hr : (p i).r ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hw : WeakPoisson z ψ H₀) (hR : factor dom A₀ B ≤ R) :
    ∀ᵐ r ∂time (span (p i) g), let t := shift (p i) g r;
      DirichletGraph (lifted (p i) (Q i) W a z t) (homGrad (p i) (L i) D a D₀ t) ∧
      TransportLaw (lifted (p i) (Q i) W a z t) (homGrad (p i) (L i) D a D₀ t)
        (liftedFlux (p i) (Q i) V F D P (L i) a H₀ t)
        (bodyLift F a D₀ t) (spill dom p i Q W a V t)
        (charge dom z V A₀ B C ((p i).signal t)) R := by
  have ht := (slot_in_time hp i (right_mem_Icc.mpr (sub_le_self _ (sq_nonneg _)))).2
  have hv := (slot_products hp d.physical.continuity hq hr hc hm d.smooth.continuous d.background).2
  filter_upwards [Isolated.inside_ae p i g,hs.shifted ht (open_windows p T),
    hs.shifted ht d.graph,hs.shifted ht hv,hs.shifted ht d.physical.physical,
    hs.shifted ht (ae_restrict_mem measurableSet_Icc)]
    with r h ho hg hb hP ht'
  dsimp only [lifted,homGrad,liftedFlux,bodyLift]
  rw [hs.agrees (R := fun j => Flux.passive (p j) (Q j) V - L j) hp (d.physical.passive i) W h,hs.gradient hp L D h ho]
  have he := hs.transport hp d.field hP hb h (ho i)
  refine ⟨hg,?_⟩
  have he' := transport_law d.field d.lift hg hw (d.amplitude _ ht') (d.derivative _ ht')
    (he.1.trans_le (packet_kinetic hq hr hc _)) hR he.2 (F (shift (p i) g r))
  exact he'

end SingleControl.Pulse.Cartesian.SlotEnergy
