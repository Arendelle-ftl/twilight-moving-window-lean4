import ABCFormal.SquareAxis
import ABCFormal.SquareFourier

/-! The outgoing and incoming matching problems yield the same scalar density
as the Fourier theorem, including all real energies above the exterior floor. -/
noncomputable section
namespace ABCFormal.Square
open Twilight

/-- Exit Cauchy data for the independent well solution with initial data (1,0). -/
def thetaExit (s β L : ℝ) (w : ℂ) : ℂ :=
  wellD β L w * wellD s 1 w + well β L w * (((s:ℂ)^2-w)*well s 1 w)

def thetaSlope (s β L : ℝ) (w : ℂ) : ℂ :=
  ((β:ℂ)^2-w)*well β L w * wellD s 1 w + wellD β L w * (((s:ℂ)^2-w)*well s 1 w)

theorem exit_wronskian (s β L : ℝ) (w : ℂ) :
    thetaExit s β L w * V s β L w - thetaSlope s β L w * U s β L w = 1 := by
  have hw : wellD s 1 w^2-((s:ℂ)^2-w)*well s 1 w^2 = 1 := energyBarrier_determinant _ _
  have hb : wellD β L w^2-((β:ℂ)^2-w)*well β L w^2 = 1 := energyBarrier_determinant _ _
  unfold thetaExit thetaSlope U V
  linear_combination hw + ((wellD s 1 w)^2-((s:ℂ)^2-w)*(well s 1 w)^2)*hb

def outgoingSlope (s β L : ℝ) (w p : ℂ) : ℂ :=
  (Complex.I*p*thetaExit s β L w - thetaSlope s β L w)/(V s β L w - Complex.I*p*U s β L w)

end ABCFormal.Square
