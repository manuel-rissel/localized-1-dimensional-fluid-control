# The pre-jump vorticity equation

[TwoLiftPart](../Lean/SingleControl/TwoLiftPart.lean) gives the local scalar motion for a mesh segment with initial velocity recovered from arbitrary square-integrable vorticity. The normal amplitude is continuous. Two smooth wall amplitudes are independent of it and of each other. The spatial profiles can vanish or coincide. The theorem allows nonzero values of all amplitudes at either endpoint.

* [TwoLiftFeedback](../Lean/SingleControl/TwoLiftFeedback.lean) absorbs a continuous affine flux in the homogeneous Navier–Stokes solver by rotating the corresponding volume force.
* [TwoLiftMultipliers](../Lean/SingleControl/TwoLiftMultipliers.lean) and [TwoLiftFlux](../Lean/SingleControl/TwoLiftFlux.lean) use smooth inverse curl and a Poisson primitive for each wall lift. They express all the remaining transport terms as a continuous affine function of the homogeneous vorticity.
* [TwoLiftMotion](../Lean/SingleControl/TwoLiftMotion.lean) adds the lifts back and proves the scalar flux identity, continuity in L², and the square-integrable gradient with homogeneous Dirichlet graph after subtraction of both lifts.
* [TwoLiftGreen](../Lean/SingleControl/TwoLiftGreen.lean) proves the wall Green identity. [TwoLiftRead](../Lean/SingleControl/TwoLiftRead.lean) identifies the final scalar with the prescribed effective readout by uniqueness.

These statements concern a single interval. The jump map and estimates after passive-packet subtraction belong to the subsequent assembly.
