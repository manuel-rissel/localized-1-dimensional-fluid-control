module
public import SingleControl.CalibrationOnGrid
public import SingleControl.SignedClocked

/-! # The boundary statement from the physical clock and signed grid -/

@[expose] public noncomputable section
namespace SingleControl.Calibration

/-- The clock supplies the finite kicked controls. The two limits yield the
available traces and hence the single-profile boundary result. -/
theorem boundary : SingleControl.Wall.BoundaryStatement :=
  Clocked.boundary Signed.physical_clock

end SingleControl.Calibration
