module
-- Modified for this formalization under Apache-2.0. See NOTICE.
public import Planar.Extras.TorusCurl.Estimates

/-! # Lemma 3.1 and (A.13) on the physical torus -/

@[expose] public noncomputable section
namespace Planar.Extras.TorusCurl

open ControlFoundations ControlFoundations.Registry

/-- Both inverse identities, the actual mean, the distributional and
Fourier formulas, the sharp gradient identity and the all-order bounds. -/
theorem lemma_3_1 : Goal := by
  refine ⟨K, ?_, fun _ hu hs => existsUnique_curl hu hs,
    fun _ _ hu _ hw => reconstruct hu hw, ?_⟩
  · intro w hw
    have hs := (K_bound hw (SobolevNorm.memHs_zero w)).1
    exact ⟨K_velocity hw.1, K_mean w, hs, (isCurl_iff _ _).mpr ⟨hw, curl_K hw⟩,
      fun k _ => K_coeff w k, gradient_identity hw hs⟩
  · intro j
    exact ⟨2, by norm_num, fun _ hw hs => K_bound hw hs,
      fun _ _ hu hs hw => curl_bound hu hs hw⟩

end Planar.Extras.TorusCurl
