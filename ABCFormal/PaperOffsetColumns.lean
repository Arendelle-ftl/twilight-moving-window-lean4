import ABCFormal.ProfileWallColumn
import ABCFormal.CapDoubleGreen
import ABCFormal.PaperOffsetEvolution

/-! Entire-energy Cauchy columns of the shifted rectangle. They solve the
equation on all three physical regions, including each interface from its
right, and agree there with the closed-form modes in the spectral density. -/

noncomputable section
namespace ABCFormal.PaperOffsetColumns
open Set Complex Twilight ProfileTransfer Square CapWave
open scoped ENNReal ComplexConjugate

private theorem zeroS (s : ℝ) (z : ℂ) : well s 0 z = 0 := by
  rw [well, energyBarrierSine_eq _ (energySqrt_sq _)]
  simp [sinhOverK]

private theorem zeroC (s : ℝ) (z : ℂ) : wellD s 0 z = 1 := by
  rw [wellD, energyBarrierCosine_eq _ (energySqrt_sq _)]
  simp

/-- Transfer through a constant layer of potential s², initialized at the
physical coordinate o with entire energy data A,B. -/
private def layer (s o : ℝ) (A B : ℂ → ℂ)
    (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z) :
    Column (fun _ => s^2) := by
  let Y z x := wellD s (x-o) z*A z + well s (x-o) z*B z
  let V z x := ((s:ℂ)^2-z)*well s (x-o) z*A z + wellD s (x-o) z*B z
  have Ds (z : ℂ) (x : ℝ) : HasDerivAt (fun t => well s (t-o) z) (wellD s (x-o) z) x := by
    simpa [Function.comp_def] using! ((rectangular_regular_ode s 0 z (x-o)).1.1.scomp x ((hasDerivAt_id x).sub_const o))
  have Dc (z : ℂ) (x : ℝ) : HasDerivAt (fun t => wellD s (t-o) z)
      (((s:ℂ)^2-z)*well s (x-o) z) x := by
    simpa [Function.comp_def] using! ((rectangular_regular_ode s 0 z (x-o)).1.2.scomp x ((hasDerivAt_id x).sub_const o))
  have Dy (z : ℂ) (x : ℝ) : HasDerivAt (Y z) (V z x) x :=
    ((Dc z x).mul_const _).add ((Ds z x).mul_const _)
  have Dv (z : ℂ) (x : ℝ) : HasDerivAt (V z) ((((s^2:ℝ):ℂ)-z)*(Y z x)) x := by
    apply ((((Ds z x).const_mul ((s:ℂ)^2-z)).mul_const _).add ((Dc z x).mul_const _)).congr_deriv
    dsimp only [Y]
    push_cast
    ring
  refine ⟨Y,V,fun z => continuous_iff_continuousAt.mpr fun x => (Dy z x).continuousAt,
    fun z => continuous_iff_continuousAt.mpr fun x => (Dv z x).continuousAt,
    fun z x => (Dy z x).hasDerivWithinAt, fun z x => (Dv z x).hasDerivWithinAt, ?_, ?_⟩
  · exact fun x z => ((wellD_analytic s (x-o) z).mul (hA z)).add ((well_analytic s (x-o) z).mul (hB z))
  · exact fun x z => (((analyticAt_const.sub analyticAt_id).mul (well_analytic s (x-o) z)).mul (hA z)).add
      ((wellD_analytic s (x-o) z).mul (hB z))

private def extend {W : ℝ → ℝ} (f : Column W) (o s : ℝ) :
    Column (join o W (fun _ => s^2)) :=
  joinColumn o f (layer s o (fun z => f.y z o) (fun z => f.v z o) (f.ay o) (f.av o))
    (fun z => by simp [layer, zeroS, zeroC]) (fun z => by simp [layer, zeroS, zeroC])

private theorem extend_left {W : ℝ → ℝ} (f : Column W) (o s : ℝ) (z : ℂ) {t : ℝ} (ht : t ≤ o) :
    (extend f o s).y z t = f.y z t ∧ (extend f o s).v z t = f.v z t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [extend, joinColumn, join, layer, zeroS, zeroC]
  · simp [extend, joinColumn, join, not_le_of_gt h]

private theorem extend_right {W : ℝ → ℝ} (f : Column W) (o s : ℝ) (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (extend f o s).y z (o+t) = wellD s t z*f.y z o + well s t z*f.v z o ∧
    (extend f o s).v z (o+t) = ((s:ℂ)^2-z)*well s t z*f.y z o + wellD s t z*f.v z o := by
  simp [extend, joinColumn, join, le_add_of_nonneg_right ht, layer]

def potential (s b L : ℝ) : ℝ → ℝ :=
  join (1+L) (join 1 (fun _ => s^2) (fun _ => b^2)) (fun _ => (0:ℝ)^2)

private def sinWell (s : ℝ) := layer s 0 (fun _ => 0) (fun _ => 1)
  (fun _ => analyticAt_const) (fun _ => analyticAt_const)

private def cosWell (s : ℝ) := layer s 0 (fun _ => 1) (fun _ => 0)
  (fun _ => analyticAt_const) (fun _ => analyticAt_const)

def regular (s b L : ℝ) : Column (potential s b L) := extend (extend (sinWell s) 1 b) (1+L) 0

def companion (s b L : ℝ) : Column (potential s b L) := extend (extend (cosWell s) 1 b) (1+L) 0

theorem regular_well (s b L : ℝ) (hL : 0 < L) (z : ℂ) {x : ℝ} (hx : x ≤ 1) :
    (regular s b L).y z x = well s x z ∧ (regular s b L).v z x = wellD s x z := by
  have h := extend_left (extend (sinWell s) 1 b) (1+L) 0 z (hx.trans (by linarith))
  have h' := extend_left (sinWell s) 1 b z hx
  exact ⟨(h.1.trans h'.1).trans (by simp [sinWell,layer]),
    (h.2.trans h'.2).trans (by simp [sinWell,layer])⟩

theorem companion_well (s b L : ℝ) (hL : 0 < L) (z : ℂ) {x : ℝ} (hx : x ≤ 1) :
    (companion s b L).y z x = wellD s x z ∧
      (companion s b L).v z x = ((s:ℂ)^2-z)*well s x z := by
  have h := extend_left (extend (cosWell s) 1 b) (1+L) 0 z (hx.trans (by linarith))
  have h' := extend_left (cosWell s) 1 b z hx
  exact ⟨(h.1.trans h'.1).trans (by simp [cosWell,layer]),
    (h.2.trans h'.2).trans (by simp [cosWell,layer])⟩

theorem regular_initial (s b L : ℝ) (hL : 0 < L) (z : ℂ) :
    (regular s b L).y z 0 = 0 ∧ (regular s b L).v z 0 = 1 := by
  simpa only [zeroS, zeroC] using regular_well s b L hL z (show (0:ℝ) ≤ 1 by norm_num)

theorem companion_initial (s b L : ℝ) (hL : 0 < L) (z : ℂ) :
    (companion s b L).y z 0 = 1 ∧ (companion s b L).v z 0 = 0 := by
  simpa only [zeroS, zeroC, mul_zero] using companion_well s b L hL z (show (0:ℝ) ≤ 1 by norm_num)

theorem regular_barrier (s b L : ℝ) (_hL : 0 < L) (z : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (regular s b L).y z (1+x) = U s b x z ∧ (regular s b L).v z (1+x) = V s b x z := by
  have h := extend_left (extend (sinWell s) 1 b) (1+L) 0 z (add_le_add_right hx.2 1)
  have h' := extend_right (sinWell s) 1 b z hx.1
  exact ⟨(h.1.trans h'.1).trans (by simp [sinWell,layer,U]),
    (h.2.trans h'.2).trans (by simp [sinWell,layer,V])⟩

theorem companion_barrier (s b L : ℝ) (_hL : 0 < L) (z : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (companion s b L).y z (1+x) = thetaExit s b x z ∧
    (companion s b L).v z (1+x) = thetaSlope s b x z := by
  have h := extend_left (extend (cosWell s) 1 b) (1+L) 0 z (add_le_add_right hx.2 1)
  have h' := extend_right (cosWell s) 1 b z hx.1
  exact ⟨(h.1.trans h'.1).trans (by simp [cosWell,layer,thetaExit]),
    (h.2.trans h'.2).trans (by simp [cosWell,layer,thetaSlope])⟩

theorem regular_exit (s b L : ℝ) (hL : 0 < L) (z : ℂ) :
    (regular s b L).y z (1+L) = U s b L z ∧ (regular s b L).v z (1+L) = V s b L z :=
  regular_barrier s b L hL z (right_mem_Icc.mpr hL.le)

theorem companion_exit (s b L : ℝ) (hL : 0 < L) (z : ℂ) :
    (companion s b L).y z (1+L) = thetaExit s b L z ∧
    (companion s b L).v z (1+L) = thetaSlope s b L z :=
  companion_barrier s b L hL z (right_mem_Icc.mpr hL.le)

theorem potential_cases (s b L : ℝ) (hL : 0 < L) (x : ℝ) :
    potential s b L x = if x < 1 then s^2 else if x < 1+L then b^2 else 0 := by
  by_cases h : x < 1
  · have h' : x < 1+L := by linarith
    simp [potential,join,h,not_le_of_gt h,not_le_of_gt h']
  · by_cases h' : x < 1+L <;>
      simp [potential,join,h,h',le_of_not_gt h,le_of_not_gt,not_le_of_gt]

/-- The matched-column potential is exactly the operator potential in the
energy variable measured from the exterior floor, including the two interfaces. -/
theorem potential_eq_shifted {s b q L : ℝ} (hL : 0 < L) (hb : b^2 = q^2+s^2) :
    potential s b L = PaperOffset.shiftedPotential s q L := by
  funext x
  rw [potential_cases s b L hL x, PaperOffset.shiftedPotential, hb]

theorem potential_nonnegative (s b L x : ℝ) : 0 ≤ potential s b L x := by
  unfold potential join
  split_ifs <;> positivity

/-- Essential boundedness for the canonical Green operator. -/
theorem potential_bounded (s b L : ℝ) :
    MeasureTheory.MemLp (fun x => (potential s b L x : ℂ)) ∞ Twilight.halfLineMeasure := by
  have finite : FiniteProfile (potential s b L) :=
    .glue (1+L) (.glue 1 (.smooth continuous_const) continuous_const) continuous_const
  have hm := Complex.continuous_ofReal.measurable.comp finite.measurable
  apply MeasureTheory.memLp_top_of_bound hm.aestronglyMeasurable (s^2+b^2)
  apply Filter.Eventually.of_forall
  intro x
  change ‖(potential s b L x : ℂ)‖ ≤ s^2+b^2
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold potential join
  split_ifs <;> simp [abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg b)] <;> positivity

private theorem continue_free {W : ℝ → ℝ} (f : Column W) (o : ℝ) (z : ℂ)
    {x : ℝ} (hx : 0 ≤ x) :
    (extend f o 0).y z (o+x) =
      (extend f o 0).y z o*energyBarrierCosine x (-z) +
        (extend f o 0).v z o*energyBarrierSine x (-z) ∧
    (extend f o 0).v z (o+x) =
      -z * (extend f o 0).y z o*energyBarrierSine x (-z) +
        (extend f o 0).v z o*energyBarrierCosine x (-z) := by
  have h := extend_right f o 0 z hx
  have h' := extend_left f o 0 z (le_refl o)
  rw [h.1, h.2, h'.1, h'.2]
  simp only [well,wellD,ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
  constructor <;> ring

theorem regular_exterior (s b L : ℝ) (hL : 0 < L) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (regular s b L).y z (1+L+x) =
      U s b L z*energyBarrierCosine x (-z) + V s b L z*energyBarrierSine x (-z) ∧
    (regular s b L).v z (1+L+x) =
      -z*U s b L z*energyBarrierSine x (-z) + V s b L z*energyBarrierCosine x (-z) := by
  have h := continue_free (extend (sinWell s) 1 b) (1+L) z hx
  change (regular s b L).y z _ = (regular s b L).y z _*_+(regular s b L).v z _*_ ∧
    (regular s b L).v z _ = -z*(regular s b L).y z _*_+(regular s b L).v z _*_ at h
  simpa only [(regular_exit s b L hL z).1, (regular_exit s b L hL z).2] using h

theorem companion_exterior (s b L : ℝ) (hL : 0 < L) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    (companion s b L).y z (1+L+x) =
      thetaExit s b L z*energyBarrierCosine x (-z) + thetaSlope s b L z*energyBarrierSine x (-z) ∧
    (companion s b L).v z (1+L+x) =
      -z*thetaExit s b L z*energyBarrierSine x (-z) + thetaSlope s b L z*energyBarrierCosine x (-z) := by
  have h := continue_free (extend (cosWell s) 1 b) (1+L) z hx
  change (companion s b L).y z _ = (companion s b L).y z _*_+(companion s b L).v z _*_ ∧
    (companion s b L).v z _ = -z*(companion s b L).y z _*_+(companion s b L).v z _*_ at h
  simpa only [(companion_exit s b L hL z).1, (companion_exit s b L hL z).2] using h

/-- Admissible local coordinates include both representations of either
interface. They give identical solutions at that physical point. -/
def admissible (L : ℝ) : CapSite → Prop
  | .well x => x ∈ Icc 0 1
  | .barrier x => x ∈ Icc 0 L
  | .exterior x => 0 ≤ x

theorem columns_at_site (s b L : ℝ) (hL : 0 < L) (z : ℂ) (X : CapSite) (hx : admissible L X) :
    (regular s b L).y z (X.position L) = capRegularWave s b L z X ∧
    (companion s b L).y z (X.position L) = capCompanionWave s b L z X := by
  cases X with
  | well x => exact ⟨(regular_well s b L hL z hx.2).1, (companion_well s b L hL z hx.2).1⟩
  | barrier x => exact ⟨(regular_barrier s b L hL z hx).1, (companion_barrier s b L hL z hx).1⟩
  | exterior x => exact ⟨(regular_exterior s b L hL z hx).1, (companion_exterior s b L hL z hx).1⟩

/-- For every nonzero momentum on the closed physical sheet, including
both rims and the positive imaginary axis, the matched wall factor cannot
vanish. The weighted current decreases through both steps. -/
theorem physical_wall_nonzero (s b L : ℝ) (hL : 0 < L) {p : ℂ}
    (hp : p ≠ 0) (hi : 0 ≤ p.im) : V s b L (p^2)-I*p*U s b L (p^2) ≠ 0 := by
  let u := ProfileBasis.state (regular s b L) (p^2)
  let j (x : ℝ) := (conj p * (conj (u.y x)*u.v x)).im
  have D (x : ℝ) : HasDerivWithinAt j
      (-(p.im*(normSq (u.v x)+(potential s b L x+normSq p)*normSq (u.y x)))) (Ici x) x := by
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x (u.dy x)
    have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt x ((h.mul (u.dv x)).const_mul (conj p))
    apply h'.congr_deriv
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.conjCLE_apply,
      ContinuousLinearEquiv.coe_coe, Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im, Complex.conj_im,Complex.conj_re,Complex.ofReal_im,
      Complex.ofReal_re,pow_two,Complex.normSq_apply]
    ring
  have M : MonotoneOn (fun x => -j x) (Icc 0 (1+L)) := by
    apply growth_mono (by
      exact (Complex.continuous_im.comp (continuous_const.mul
        ((Complex.continuous_conj.comp u.cy).mul u.cv))).neg.continuousOn)
      (fun x _ => (D x).neg)
    intro x _
    simp only [neg_neg]
    exact mul_nonneg hi (add_nonneg (normSq_nonneg _) (mul_nonneg
      (add_nonneg (potential_nonnegative _ _ _ x) (normSq_nonneg _)) (normSq_nonneg _)))
  have h0 : u.y 0 = 0 := (regular_initial s b L hL _).1
  have hlen : 0 ≤ 1+L := by linarith
  have hend : j (1+L) ≤ 0 := by
    have h := M (left_mem_Icc.mpr hlen) (right_mem_Icc.mpr hlen) hlen
    simpa only [j,h0,map_zero,zero_mul,mul_zero,Complex.zero_im,neg_zero,neg_nonneg] using h
  obtain ⟨y,v⟩ := regular_exit s b L hL (p^2)
  change u.y (1+L) = _ at y
  change u.v (1+L) = _ at v
  intro hf
  have hb : u.v (1+L) = I*p*u.y (1+L) := by rw [y,v]; exact sub_eq_zero.mp hf
  have hne : u.y (1+L) ≠ 0 := by
    intro hz
    have hy := y.symm.trans hz
    have hv : V s b L (p^2) = 0 := by rw [←v,hb,hz,mul_zero]
    have W := exit_wronskian s b L (p^2)
    simp [hy,hv] at W
  have hj : j (1+L) = normSq p*normSq (u.y (1+L)) := by
    dsimp only [j]
    rw [hb]
    have he : conj p*(conj (u.y (1+L))*(I*p*u.y (1+L))) =
        I*((normSq p:ℂ)*(normSq (u.y (1+L)):ℂ)) := by
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      ring
    rw [he]
    simp [Complex.mul_im,Complex.mul_re]
  exact (not_le_of_gt (mul_pos (Complex.normSq_pos.mpr hp) (Complex.normSq_pos.mpr hne))) (hj ▸ hend)

/-- The meromorphic three-region kernel used in the survival transform is
precisely the canonical ordered Dirichlet kernel of these Cauchy columns. -/
theorem kernel_at_sites (s b L : ℝ) (hL : 0 < L) (p : ℂ)
    (hf : V s b L (p^2)-I*p*U s b L (p^2) ≠ 0)
    (X Y : CapSite) (hx : admissible L X) (hy : admissible L Y) :
    PaperGreen.kernel (companion s b L) (regular s b L) (1+L) p
      (X.position L) (Y.position L) = capGreen s b L (p^2) p X Y := by
  have ⟨sX,cX⟩ := columns_at_site s b L hL (p^2) X hx
  have ⟨sY,cY⟩ := columns_at_site s b L hL (p^2) Y hy
  have ⟨u,v⟩ := regular_exit s b L hL (p^2)
  have ⟨c,d⟩ := companion_exit s b L hL (p^2)
  have divide_wave (A F B G C : ℂ) (hF : F ≠ 0) :
      A*(F*B+G*C)/F = A*(B+(G/F)*C) := by
    field_simp [hF]
  unfold PaperGreen.kernel ProfileCapGreen.outgoing ProfileCapGreen.wall ProfileCapGreen.originSlope
    capGreen outgoingSlope
  by_cases hXY : X.position L ≤ Y.position L
  · simp only [ite_eq_left hXY,min_eq_left hXY,max_eq_right hXY, sX, cY, sY, u, v, c, d]
    exact divide_wave _ _ _ _ _ hf
  · have hYX := le_of_not_ge hXY
    simp only [ite_eq_right hXY,min_eq_right hYX,max_eq_left hYX, sY, cX, sX, u, v, c, d]
    exact divide_wave _ _ _ _ _ hf

end ABCFormal.PaperOffsetColumns
