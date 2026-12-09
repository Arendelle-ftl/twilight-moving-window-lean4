import ABCFormal.ProfilePoleCapGround
import ABCFormal.ProfileWallColumn
import ABCFormal.ProfileCapConstants
import ABCFormal.ProfileCapVariational
import ABCFormal.ProfileCapSource

/-! The selected cap is a global nodeless Dirichlet eigenfunction. Its full
exponential exterior is included both in the norm and the test-function
ground-state inequality. -/
noncomputable section
namespace ABCFormal.ProfilePoleCap
open Set Filter Real MeasureTheory ProfileTransfer ProfileBasis ProfileWall Square
open scoped Topology Interval
variable {U : ℝ → ℝ} (H : FiniteProfile U)

theorem real_well {k : ℝ} (hk : k≠0) (x : ℝ) :
    well 0 x (↑(k^2):ℂ)=((Real.sin (k*x)/k:ℝ):ℂ) ∧
    wellD 0 x (↑(k^2):ℂ)=((Real.cos (k*x):ℝ):ℂ) := by
  have hp : (k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hk
  rw [Complex.ofReal_pow]
  constructor
  · rw [Complex.ofReal_div,Complex.ofReal_sin,Complex.ofReal_mul,
      eq_div_iff hp,mul_comm,ProfileCap.well_momentum]
  · have hz : ((k:ℂ)*Complex.I)^2 = -(k:ℂ)^2 := by rw [mul_pow,Complex.I_sq]; ring
    simp only [wellD,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0),zero_sub]
    rw [Twilight.energyBarrierCosine_eq _ hz,show (k:ℂ)*Complex.I*x=k*x*Complex.I by ring,
      Complex.cosh_mul_I,Complex.ofReal_cos,Complex.ofReal_mul]

theorem regular_barrier_data {k : ℝ} (hk : k≠0) (a q : ℝ) {x : ℝ} (hx : 0≤x) :
    (regular H a q).y (↑(k^2):ℂ) (a+x)=(capValue H a q k x:ℂ) ∧
    (regular H a q).v (↑(k^2):ℂ) (a+x)=(capSlope H a q k x:ℂ) := by
  obtain ⟨hn,hv,hs,hj⟩ := real_columns H q k hx
  obtain ⟨hu,hc⟩ := real_well hk a
  obtain ⟨hy,hd⟩ := regular_exit H a hx q (↑(k^2):ℂ)
  rw [hu,hc,Complex.ofReal_pow] at hy hd
  rw [Complex.ofReal_pow]
  constructor
  · rw [hy,← hn,← hs,capValue]
    push_cast
    rfl
  · rw [hd,← hv,← hj,capSlope]
    push_cast
    rfl

theorem regular_interior_pos {k a d q : ℝ} (hk : k≠0)
    (hwell : ∀ x∈Ioc 0 a, 0<Real.sin (k*x)/k)
    (hbar : ∀ x∈Icc 0 d, 0<capValue H a q k x)
    {x : ℝ} (hx : x∈Ioc 0 (a+d)) : 0<((regular H a q).y (k^2:ℝ) x).re := by
  by_cases h : x<a
  · rw [(regular_well H h q _).1,(real_well hk x).1,Complex.ofReal_re]
    exact hwell x ⟨hx.1,h.le⟩
  · have hx0 : 0≤x-a := by linarith
    have hx1 : x-a≤d := by linarith [hx.2]
    have h := (regular_barrier_data H hk a q hx0).1
    rw [add_sub_cancel] at h
    rw [h, Complex.ofReal_re]
    exact hbar _ ⟨hx0,hx1⟩

theorem regular_exit_robin {k a d q h : ℝ} (hk : k≠0) (hd : 0≤d)
    (hbar : ∀ x∈Icc 0 d, 0<capValue H a q k x)
    (hr : capSlope H a q k d+h*capValue H a q k d=0) :
    (regular H a q).v (k^2:ℝ) (a+d)+(h:ℂ)*(regular H a q).y (k^2:ℝ) (a+d)=0 ∧
    (regular H a q).y (k^2:ℝ) (a+d)≠0 := by
  obtain ⟨hv,hs⟩ := regular_barrier_data H hk a q hd
  rw [hv,hs,← Complex.ofReal_mul,← Complex.ofReal_add,hr,Complex.ofReal_zero]
  exact ⟨rfl,Complex.ofReal_ne_zero.mpr (hbar _ (right_mem_Icc.mpr hd)).ne'⟩

end ABCFormal.ProfilePoleCap
