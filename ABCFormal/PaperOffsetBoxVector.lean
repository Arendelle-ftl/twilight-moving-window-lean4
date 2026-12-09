import ABCFormal.PaperOffsetBox
import ABCFormal.MovingGroundVectors

noncomputable section
namespace ABCFormal.PaperOffset
open MeasureTheory Set Filter Complex Twilight
open scoped Interval ENNReal Topology

def compactBox (x : ℝ) : ℂ :=
  (Real.sqrt 2:ℂ) * sineWeight (max 0 (min x 1))

theorem compactBox_continuous : Continuous compactBox := by
  apply continuous_const.mul
  apply (show Continuous sineWeight by unfold sineWeight; fun_prop).comp
  fun_prop

theorem compactBox_support : HasCompactSupport compactBox := by
  apply HasCompactSupport.intro (K:=Icc 0 1) isCompact_Icc
  intro x hx
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h|h
  · simp [compactBox,max_eq_left ((min_le_left ..).trans h.le),sineWeight]
  · simp [compactBox,min_eq_right h.le,sineWeight]

def boxVec : HalfLineSpace :=
  (compactBox_continuous.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) compactBox_support).toLp _

theorem boxVec_ae : (boxVec : ℝ → ℂ) =ᵐ[halfLineMeasure] compactBox :=
  MemLp.coeFn_toLp _

theorem compactBox_indicator :
    compactBox = (Ioc (0:ℝ) 1).indicator (fun y => (Real.sqrt 2:ℂ)*sineWeight y) := by
  funext y
  by_cases h : y∈Ioc (0:ℝ) 1
  · simp [compactBox,h,min_eq_left h.2,max_eq_right h.1.le]
  · rw [indicator_of_notMem h]
    by_cases h0 : y≤0
    · simp [compactBox,max_eq_left ((min_le_left ..).trans h0),sineWeight]
    · have h1 : 1≤y := le_of_not_ge (fun hy => h ⟨lt_of_not_ge h0,hy⟩)
      simp [compactBox,min_eq_right h1,sineWeight]

theorem boxVec_normalized : ‖boxVec‖=1 := by
  have hi : @inner ℂ HalfLineSpace _ boxVec boxVec =
      ((∫ x, ‖compactBox x‖^2 ∂halfLineMeasure:ℝ):ℂ) := by
    rw [L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [boxVec_ae] with x hx
    rw [hx,RCLike.inner_apply']
    exact (Complex.normSq_eq_norm_sq _ ▸ Complex.normSq_eq_conj_mul_self).symm
  have hbox (x : ℝ) : ‖compactBox x‖^2 = (Ioc (0:ℝ) 1).indicator (fun y => ProfileBox.box 1 y^2) x := by
    rw [compactBox_indicator]
    by_cases hx : x∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      simp only [norm_mul, sineWeight, Complex.norm_real, Real.norm_eq_abs,
        mul_pow,sq_abs,ProfileBox.box,ProfileBox.freq,div_one]
    · simp [hx]
  have hm : (∫ x, ‖compactBox x‖^2 ∂halfLineMeasure)=1 := by
    simp_rw [hbox]
    change (∫ x in Ioi 0,(Ioc (0:ℝ) 1).indicator (fun y => ProfileBox.box 1 y^2) x)=_
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0),
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    exact ProfileBox.box_normalized (by norm_num)
  rw [hm,ofReal_one] at hi
  have hs := norm_sq_eq_re_inner (𝕜:=ℂ) boxVec
  rw [hi] at hs
  change ‖boxVec‖^2=1 at hs
  nlinarith [norm_nonneg boxVec]

private theorem box_interval (f : ℝ → ℂ) :
    (∫ x in Ioi (0:ℝ),f x*compactBox x) =
      (Real.sqrt 2:ℂ)*∫ x in (0:ℝ)..1,f x*sineWeight x := by
  rw [compactBox_indicator]
  have eq : (fun x => f x*(Ioc (0:ℝ) 1).indicator (fun y => (Real.sqrt 2:ℂ)*sineWeight y) x) =
      (Ioc (0:ℝ) 1).indicator (fun x => (Real.sqrt 2:ℂ)*(f x*sineWeight x)) := by
    funext x
    by_cases hx : x∈Ioc (0:ℝ) 1
    · simp [hx]; ring
    · simp [hx]
  rw [eq,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_const_mul]

/-- A compact-source point kernel gives the scalar matrix element after two
ordinary integrations on (0,1), including both copies of √2. -/
theorem boxed_pairing {u : HalfLineSpace} (G K : ℝ → ℝ → ℂ)
    (h : (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ),G x y*compactBox y)
    (hGK : ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1, G x y=K x y) :
    @inner ℂ _ _ boxVec u =
      2*∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, sineWeight x*K x y*sineWeight y := by
  rw [L2.inner_def]
  have eq : (fun x => @inner ℂ ℂ _ (boxVec x) (u x)) =ᵐ[halfLineMeasure]
      fun x => (∫ y in Ioi (0:ℝ),G x y*compactBox y)*compactBox x := by
    filter_upwards [boxVec_ae,h] with x hx hy
    rw [hx,hy,RCLike.inner_apply']
    have realBox : (starRingEnd ℂ) (compactBox x) = compactBox x := by
      simp only [compactBox,sineWeight,map_mul,Complex.conj_ofReal]
    rw [realBox]; ring
  rw [integral_congr_ae eq]
  change (∫ x in Ioi (0:ℝ), (∫ y in Ioi (0:ℝ), G x y*compactBox y)*compactBox x) = _
  rw [box_interval]
  simp_rw [box_interval]
  have he : ((Real.sqrt 2:ℂ))^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have row (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      ((Real.sqrt 2:ℂ)*(∫ y in (0:ℝ)..1,G x y*sineWeight y))*sineWeight x =
        (Real.sqrt 2:ℂ)*(∫ y in (0:ℝ)..1,sineWeight x*K x y*sineWeight y) := by
    rw [mul_assoc,←intervalIntegral.integral_mul_const]
    apply congrArg (fun t : ℂ => (Real.sqrt 2:ℂ)*t)
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hy
    change G x y * sineWeight y * sineWeight x = sineWeight x*K x y*sineWeight y
    rw [hGK x hx y hy]
    ring
  calc
    _ = (Real.sqrt 2:ℂ)*∫ x in (0:ℝ)..1,
        (Real.sqrt 2:ℂ)*(∫ y in (0:ℝ)..1,sineWeight x*K x y*sineWeight y) := by
          apply congrArg (fun t : ℂ => (Real.sqrt 2:ℂ)*t)
          apply intervalIntegral.integral_congr
          exact fun x hx => row x (uIcc_of_le (by norm_num : (0:ℝ)≤1) ▸ hx)
    _ = _ := by rw [intervalIntegral.integral_const_mul,←mul_assoc,←pow_two,he]

end ABCFormal.PaperOffset
