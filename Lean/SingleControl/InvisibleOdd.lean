module
public import SingleControl.InvisibleDetection

/-! # Reflection of every active Dirichlet block, independent of the outlet -/

@[expose] public noncomputable section
namespace SingleControl.Invisible
open Set MeasureTheory Filter LocalizedBoundary LocalizedBoundary.Spatial
open scoped Topology InnerProductSpace

variable {Ω Γ : Set Plane} {ν T : ℝ}

open EndpointRank Planar.ArcControl Reflection

variable {c : Arcs Ω Γ} {p : Densities c} {φ : ℝ → ℝ} {Z : Scalar Ω} {a : ℝ}

theorem silent_blocks (dom : Domain Ω Γ) (p : Densities c) (hφ : Inlet.Trace c φ)
    (hZ : HarmonicExtension c φ Z) (m : DirichletModes Ω) (L : X Ω →L[ℝ] ℝ)
    (hs : ∀ u y, wallEnd p φ 1 1 2 0 0 u y → L y = 0) (r : ℝ) :
    L (reconstruction dom.curl_bijective (block m r Z)) = 0 := by
  obtain ⟨W,P,hW,_,he,hp⟩ := first_variation (E := ℝ) dom p hφ one_pos one_pos
    (by norm_num : (1:ℝ) < 2)
  rw [unique_extension dom hZ hW]
  by_cases hz : block m r W = 0
  · simp [hz]
  have h := (hp m L).2.1
  have h0 : L ∘ P = fun _ => 0 := funext (fun u => hs u _ ((he _ _).mpr rfl))
  have hd : fderiv ℝ (L ∘ P) 0 = 0 := by
    rw [h0]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (0 : space 1 2 true)).fderiv
  have hb : L (reconstruction dom.curl_bijective (block m r W)) ∈
      images m (L.comp (reconstruction dom.curl_bijective).toContinuousLinearMap) W :=
    Submodule.subset_span ⟨_,block_ne m hz,rfl⟩
  rw [← h,hd] at hb
  obtain ⟨u,hu⟩ := hb
  exact hu.symm

variable {S : Mirror}

theorem fixed_mode_velocity (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (hZ : HarmonicExtension c φ Z) (m : DirichletModes Ω) (r : ℝ) :
    let y := val Ω (reconstruction dom.curl_bijective (block m r Z))
    S.velocity (S.preserve dom.isOpen h.maps) y = y := by
  let V := S.velocity (S.preserve dom.isOpen h.maps)
  let A := V.comp (val Ω) - val Ω
  let z := reconstruction dom.curl_bijective (block m r Z)
  let L := (innerSL ℝ (A z)).comp A
  have hs : ∀ u y, wallEnd p φ 1 1 2 0 0 u y → L y = 0 := by
    rintro u y ⟨s,h0,hT⟩
    have he := h.fixed_from_rest dom hφ.smooth.continuous one_pos s h0
      (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 2))
    rw [hT] at he
    have hy : A y = 0 := sub_eq_zero.mpr he
    simp [L,hy]
  have hw : ⟪A z,A z⟫_ℝ = 0 := silent_blocks dom p hφ hZ m L hs r
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)

theorem curl_fixed (dom : Domain Ω Γ) (h : MapsTo S.act Ω Ω) (z : X Ω)
    (hz : S.velocity (S.preserve dom.isOpen h) (val Ω z) = val Ω z) :
    S.scalar (S.preserve dom.isOpen h) (curl Ω z) = curl Ω z := by
  let hm := S.preserve dom.isOpen h
  let v : X Ω := ⟨S.jet hm z.val,S.jet_mem hm h z.val z.property.1,
    S.preserves_solenoidal hm (u := val Ω z) z.property.2⟩
  have hv : curl Ω v = S.scalar hm (curl Ω z) :=
    (curl_agrees v _).mp (S.pull_curl hm h ⟨z.val,z.property.1⟩ ((curl_agrees z _).mpr rfl))
  exact hv.symm.trans (congrArg (curl Ω) (val_injective dom.isOpen (show val Ω v = val Ω z from hz)))

theorem fixed_blocks (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (hZ : HarmonicExtension c φ Z) (m : DirichletModes Ω) (r : ℝ) :
    S.scalar (S.preserve dom.isOpen h.maps) (block m r Z) = block m r Z := by
  have he := curl_fixed (S := S) dom h.maps _ (fixed_mode_velocity dom hφ h hZ m r)
  rwa [curl_reconstruction] at he

theorem odd_blocks (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (hZ : HarmonicExtension c φ Z) (m : DirichletModes Ω) (r : ℝ) :
    ∀ᵐ x ∂volume.restrict Ω, block m r Z x = -block m r Z (S.act x) := by
  have he := S.scalar_ae (S.preserve dom.isOpen h.maps) (block m r Z)
  rwa [fixed_blocks dom hφ h hZ] at he

theorem odd_extension (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (hZ : HarmonicExtension c φ Z) :
    ∀ᵐ x ∂volume.restrict Ω, Z x = -Z (S.act x) := by
  obtain ⟨m⟩ := dirichlet_modes dom.isOpen dom.bounded
  have he := S.scalar_ae (S.preserve dom.isOpen h.maps) Z
  have ht := (block_sum m Z).mapL (S.scalar (S.preserve dom.isOpen h.maps))
  have hh := ht.unique ((block_sum m Z).congr_fun (fun r => fixed_blocks dom hφ h hZ m r))
  rwa [hh] at he

theorem symmetric_mass (dom : Domain Ω Γ) (hφ : Inlet.Trace c φ)
    (h : Symmetric S p φ) (hZ : HarmonicExtension c φ Z) (m : DirichletModes Ω) (r : ℝ) :
    (∫ x in Ω,block m r Z x) = 0 := by
  rw [← integral_apply dom,mass_block]
  have hs : ∀ u y, wallEnd p φ 1 1 2 0 0 u y → observe dom y = 0 := by
    rintro u y ⟨s,h0,hT⟩
    rw [observe_apply,← hT]
    exact h.obstruction dom hφ.smooth.continuous one_pos (by norm_num) s h0
  rw [silent_blocks dom p hφ hZ m (observe dom) hs,mul_zero]

end SingleControl.Invisible
