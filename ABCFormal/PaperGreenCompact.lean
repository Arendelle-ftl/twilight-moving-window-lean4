import ABCFormal.PaperGreenCap

/-! The point Green integral solves the actual closed-operator equation
for arbitrary compactly supported continuous data on the whole half-line. -/
noncomputable section
namespace ABCFormal.PaperGreen
open Complex MeasureTheory Set Filter Twilight MovingGreen ProfileBasis ProfileTransfer ProfileCapGreen
open scoped Topology Interval ENNReal

theorem outgoing_plane {V : ℝ → ℝ} {n s : Column V} {b : ℝ} (hb : 0 ≤ b)
    (hn : ∀ z, n.y z 0 = 1 ∧ n.v z 0 = 0)
    (hs : ∀ z, s.y z 0 = 0 ∧ s.v z 0 = 1) (hV : ∀ x, b ≤ x → V x = 0)
    (p : ℂ) {x : ℝ} (hx : b ≤ x) :
    (outgoing n s b p).y x = incident p b x := by
  let o := outgoing n s b p
  let e := incident p b
  have he (t : ℝ) := incident_deriv p b t
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun y => (he y).continuousAt
  have eb : e b = 1 := by simp [e,incident]
  have en (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hy,hv⟩ := exit_data hb hn hs p
  change o.y b = 1 at hy
  change o.v b = I*p at hv
  have eqD {y : ℝ} (hyb : b ≤ y) : o.v y=I*p*o.y y := by
    let G := fun t => e t*(o.v t-(I*p)*o.y t)
    have hc : Continuous G := ec.mul (o.cv.sub (continuous_const.mul o.cy))
    have hder (t : ℝ) (ht : t ∈ Ico b y) : HasDerivWithinAt G 0 (Ici t) t := by
      apply ((he t).hasDerivWithinAt.mul ((o.dv t).sub ((o.dy t).const_mul (I*p)))).congr_deriv
      rw [hV _ ht.1,ofReal_zero]
      change I*p*e t*(o.v t-I*p*o.y t)+e t*((0-p^2)*o.y t-I*p*o.v t)=0
      linear_combination -(e t*o.y t)*p^2*I_sq
    have H := constant_of_has_deriv_right_zero hc.continuousOn hder y ⟨hyb,le_rfl⟩
    change e y*(o.v y-I*p*o.y y) = e b*(o.v b-I*p*o.y b) at H
    rw [hy,hv,mul_one,sub_self,mul_zero] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (en y))
  have hc : Continuous (fun y => o.y y / e y) := o.cy.div ec en
  have hder (y : ℝ) (hyb : y ∈ Ico b x) :
      HasDerivWithinAt (fun t => o.y t / e t) 0 (Ici y) y := by
    apply ((o.dy y).div (he y).hasDerivWithinAt (en y)).congr_deriv
    change (o.v y*e y-o.y y*(I*p*e y))/e y^2=0
    rw [eqD hyb.1]
    ring
  have H := constant_of_has_deriv_right_zero hc.continuousOn hder x ⟨hx,le_rfl⟩
  change o.y x / e x = o.y b / e b at H
  rw [hy,eb,div_one] at H
  exact ((div_eq_iff (en x)).mp H).trans (one_mul _)

theorem integrate_ordered (s o : ℝ → ℂ) (cs : Continuous s) (co : Continuous o) (F : ℂ)
    {f : ℝ → ℂ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y, R ≤ y → f y=0)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Ioi (0:ℝ), (s (min x y)*o (max x y)/F)*f y) =
      (o x*left (s) f x +
      s x * (∫ y in x..R, o y*f y)) / F := by
  let T := max R x
  let K := fun y => (s (min x y)*o (max x y)/F) * f y
  have hT : 0 ≤ T := hR.trans (le_max_left ..)
  have hxT : x ≤ T := le_max_right .. 
  have hc : Continuous K :=
    ((cs.comp (continuous_const.min continuous_id) |>.mul
      (co.comp (continuous_const.max continuous_id))).div_const _).mul hf
  have stop : (∫ y in Ioi (0:ℝ), K y) = ∫ y in (0:ℝ)..T, K y := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : 0<y
    · by_cases hyT : y≤T
      · simp [hy,hyT]
      · have hz := hsupp y ((le_max_left ..).trans (lt_of_not_ge hyT).le)
        simp [hy,hyT,K,hz]
    · simp [hy]
  have lo : (∫ y in (0:ℝ)..x, K y) = (o x / F)*left (s) f x := by
    rw [left, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx] at hy
    simp only [K,min_eq_right hy.2,max_eq_left hy.2]
    ring
  have hi : (∫ y in x..T, K y) = (s x / F)*(∫ y in x..T, o y*f y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hxT] at hy
    simp only [K,min_eq_left hy.1,max_eq_right hy.1]
    ring
  have tail : (∫ y in R..T, o y*f y) = 0 := by
    calc
      _ = ∫ _y in R..T, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (show R≤T from le_max_left ..)] at hy
        simp [hsupp y hy.1]
      _ = 0 := by simp
  have hcont := co.fun_mul hf
  have H := intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ:=volume) x R)
    (hcont.intervalIntegrable R T)
  rw [tail,add_zero] at H
  rw [stop,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x T),lo,hi,← H]
  change (o x/F)*left (s) f x + s x/F*_ = (o x * _ + s x * _)/F
  ring

/-- The graph equation is the defining resolvent equation. It applies without
any restriction on how far past the potential either the source or detector lies. -/
theorem compact_kernel_graph {V : ℝ → ℝ}
    (hV : MemLp (fun x => (V x:ℂ)) ∞ halfLineMeasure)
    {n s : Column V} (hn : ∀ z, n.y z 0=1 ∧ n.v z 0=0)
    (hs : ∀ z, s.y z 0=0 ∧ s.v z 0=1)
    {b : ℝ} (hb : 0 ≤ b) (hfree : ∀ x, b ≤ x → V x=0)
    {p : ℂ} (hp : 0<p.im) (hF : wall s b p ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    let F := (hf.memLp_of_hasCompactSupport (μ:=halfLineMeasure) (p:=2) hc).toLp f
    ∃ u : HalfLineSpace,
      (u,p^2 • u+F) ∈ (hamiltonian V hV).graph ∧
      (u : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => ∫ y in Ioi (0:ℝ), kernel n s b p x y*f y := by
  obtain ⟨r,hr,hcut⟩ := compactSource_exists_positive_cutoff hc
  let R := max r b
  have hR : 0≤R := hr.le.trans (le_max_left ..)
  have hcut' (x : ℝ) (hx : R≤x) : f x=0 := hcut x ((le_max_left ..).trans hx)
  let o := outgoing n s b p
  let u := inside (state s (p^2)) o hf R 0 hF (outgoing_wronskian b p hn hs le_rfl)
  have hw : u.y 0=0 := by simp [u,inside,state,left,(hs _).1]
  let L := left (s.y (p^2)) f R / wall s b p
  have hleft {x : ℝ} (hx : R ≤ x) :
      left (s.y (p^2)) f x = left (s.y (p^2)) f R := by
    apply Eq.symm
    have hi := (s.cy (p^2)).fun_mul hf
    have ha := intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (μ:=volume) 0 R)
      (hi.intervalIntegrable R x)
    have hzero : (∫ y in R..x, s.y (p^2) y*f y)=0 := by
      calc
        _ = ∫ _y in R..x, (0:ℂ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hx] at hy
          simp [hcut' y hy.1]
        _ = 0 := by simp
    simpa only [hzero,add_zero,left] using ha
  have hext {x : ℝ} (hx : R ≤ x) : u.y x= L*incident p b x := by
    have hzero : (∫ y in x..R, o.y y*f y)=0 := by
      calc
        _ = ∫ _y in x..R, (0:ℂ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_comm,uIcc_of_le hx] at hy
          simp [hcut' y hy.1]
        _ = 0 := by simp
    change (o.y x*left (s.y (p^2)) f x + s.y (p^2) x * ((∫ y in x..R, o.y y*f y)+0)) /
      wall s b p = _
    rw [hzero,hleft hx]
    have he : o.y x=incident p b x := outgoing_plane hb hn hs hfree p ((le_max_right ..).trans hx)
    rw [he]
    dsimp [L]; ring
  have hu : MemLp u.y 2 halfLineMeasure := by
    apply continuous_memLp_two_of_exp_norm_tail u.cy hR hp (C:=‖L‖*Real.exp (-p.im*(R-b)))
    intro x hx
    rw [hext hx,norm_mul,incident,norm_exp]
    have he : (I*p*((x-b:ℝ):ℂ)).re = -p.im*(x-b) := by simp [Complex.mul_re]
    rw [he, show -p.im*(x-b)=(-p.im*(x-R))+(-p.im*(R-b)) by ring,Real.exp_add]
    ring
  let hf2 : MemLp f 2 halfLineMeasure := hf.memLp_of_hasCompactSupport hc
  refine ⟨hu.toLp u.y,forced_graph hV u hw hu hf2,?_⟩
  filter_upwards [hu.coeFn_toLp,ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with x hh hx
  rw [hh]
  change _ = ∫ y in Ioi (0:ℝ), ((s.y (p^2) (min x y))*o.y (max x y)/wall s b p)*f y
  rw [integrate_ordered (s.y (p^2)) o.y (s.cy _) o.cy _ hf hR hcut' hx.le]
  simp only [u,inside,state,right,add_zero,o]

end ABCFormal.PaperGreen
