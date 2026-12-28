module

public import Boundary.GatePair

/-!
# Default choice for the original fixed-profile interface

The interior-control modules prescribe both wall amplitudes to be zero.
This default makes their choice of densities explicit. The general
boundary construction is checked independently of this module.
-/

attribute [instance low] LocalizedBoundary.GatePair.symmetric
