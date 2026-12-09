import ABCFormal.CapTightness
import ABCFormal.PoschlCapWeight
noncomputable section
namespace ABCFormal.PoschlSeries
open Set Real Filter MeasureTheory ABCFormal.PoschlTeller
open scoped Topology Interval

theorem cap_tight_bounds {c : ℝ} (hc : 0<c) (E : ℝ) (hE : 0≤E) :
    ∃ L K : ℝ, 1≤L ∧ 0<K ∧ ∀ᶠ q : ℝ in atTop, ∀ (eig : ℝ) (ψ dψ : ℝ→ℝ),
      CappedPreparation q (log (c*q)) eig E ψ dψ →
      (∀ x ∈ Icc L (log (c*q)), (regularValue (q^2) (log (c*q)) 0 x).re*ψ x ≤ K*exp (-x)) ∧
      eig*(∫ x in (0:ℝ)..log (c*q), (regularValue (q^2) (log (c*q)) 0 x).re*ψ x) ≤ K := by
  let L := max (preparationRadius c E) (1+log c)
  have h1 : 1≤L := (le_max_left 1 _).trans (le_max_left ..)
  have hL0 := zero_le_one.trans h1
  let C := 2*(c*exp 1)
  let M := exp ((1+(2*exp L/c)^2)*L)
  let H := (1+E)*M*(L*(1+E))*exp (E*C*exp (-L))
  have hC : 0<C := by dsimp [C]; positivity
  have hM : 0<M := exp_pos _
  have hH : 0<H := by dsimp [H]; have := zero_lt_one.trans_le h1; positivity
  refine ⟨L,(1+C)*H,h1,by positivity,?_⟩
  have htop : Tendsto (fun q : ℝ => log (c*q)) atTop atTop := tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (max 4 (E+4)),htop.eventually_ge_atTop L] with q hq hB
  intro eig ψ dψ h
  let B := log (c*q)
  let u := fun x => (regularValue (q^2) B 0 x).re
  let V := fun x => q^2/cosh (x-B)^2
  have h4 := (le_max_left _ _).trans hq
  have hqE := (le_max_right _ _).trans hq
  have hqp : 0<q := by linarith
  have hB' : 0≤B := hL0.trans hB
  obtain ⟨v,hs⟩ := regularValue_zero_real_IVP (sq_pos_of_pos hqp) B
  let W := fun x => v x*ψ x-u x*dψ x
  let m := sqrt (q^2-eig)
  have hm : 0<m := sqrt_pos.mpr (by nlinarith [h.eigen_le, sq_nonneg (q-2)])
  have hm2 : m^2=q^2-eig := sq_sqrt (by nlinarith [h.eigen_le,sq_nonneg (q-2)])
  obtain ⟨hdcap,_⟩ := capped_decaying_branch h.toPreparedEnergy hB' hm (fun x hx => by
    have heq := h.equation x (hB'.trans hx)
    change HasDerivAt dψ ((cappedPotential q B x-eig)*ψ x) x at heq
    simpa [cappedPotential,potential,min_eq_right hx,hm2] using heq)
  have hBC : dψ B≤0 := by rw [hdcap]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (h.nonneg _ hB')
  have hv0 (x : ℝ) (_ : 0≤x) : 0≤V x := by dsimp [V]; positivity
  have eqV (x : ℝ) (hx : x≤B) : cappedPotential q B x = V x := by simp [V,cappedPotential,potential,min_eq_left hx,div_pow]
  have heq (x : ℝ) (hx : x∈Icc 0 B) : HasDerivAt dψ ((V x-eig)*ψ x) x := by
    simpa only [← eqV x hx.2] using h.equation x hx.1
  have hforb (x : ℝ) (hx : x∈Icc L B) : eig≤V x := by
    have hh := capped_tail_floor (R:=preparationRadius c E) (x:=x) hc hqp
      ((le_max_left ..).trans hB) ((le_max_left ..).trans hx.1)
    rw [eqV x hx.2] at hh
    have h2 : 2*(1+E)≤exp (preparationRadius c E)/c := by
      rw [le_div_iff₀ hc,mul_comm _ c,← mul_assoc]
      have he := Real.exp_le_exp.mpr (le_max_right 1 (log (2*c*(1+E))))
      rw [Real.exp_log (by positivity)] at he
      dsimp [preparationRadius]; linarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0≤2*(1+E)) h2 2,sq_nonneg E,h.eigen_le]
  have hdown (x : ℝ) (hx : x∈Icc L B) : dψ x≤0 := by
    apply le_trans _ hBC
    exact image_le_of_deriv_right_le_deriv_boundary (f:=fun _ => dψ x) (f':=fun _ => 0)
      (a:=x) (b:=B) continuousOn_const (fun _ _ => hasDerivWithinAt_const ..) le_rfl
      h.dcont.continuousOn (fun t ht => (heq t ⟨(hL0.trans hx.1).trans ht.1,ht.2.le⟩).hasDerivWithinAt)
      (fun t ht => mul_nonneg (sub_nonneg.mpr (hforb t ⟨hx.1.trans ht.1,ht.2.le⟩))
        (h.nonneg t ((hL0.trans hx.1).trans ht.1))) (right_mem_Icc.mpr hx.2)
  have hposF (x : ℝ) (hx : 0≤x) : 0≤u x*ψ x := mul_nonneg
    (hx.trans (hs.lower_bounds hv0 x hx).1) (h.nonneg x hx)
  have hrel (x : ℝ) (hx : x∈Icc L B) : W x = eig*(∫ y in (0:ℝ)..x,u y*ψ y) := by
    exact (cap_interior_overlap hs hv0 h.eigen_pos hL0 hx.1 h.wall h.nonneg h.deriv
      (fun t ht => heq t ⟨ht.1,ht.2.trans hx.2⟩) (fun t ht => hforb t ⟨ht.1,ht.2.trans hx.2⟩)
      (hdown x hx)).2
  have hWL0 : 0≤W L := by
    rw [hrel L (left_mem_Icc.mpr hB)]
    exact mul_nonneg h.eigen_pos.le (intervalIntegral.integral_nonneg hL0 (fun _ ht => hposF _ ht.1))
  have hWL : W L≤(1+E)*M*(L*(1+E)) := by
    have hI := (innerOverlap_bounds hc hqp hL0 h.cont.continuousOn (fun t ht => h.nonneg t ht.1)).2
    have hJ : (∫ x in (0:ℝ)..L, ψ x) ≤ L*(1+E) := by
      have H' := intervalIntegral.integral_mono_on hL0 (h.cont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ:=volume) (c:=1+E)) (fun x hx => show ψ x≤1+E by
          have Hx := h.point_bound hx.1; nlinarith [sq_nonneg (ψ x-1),h.nonneg x hx.1])
      simpa [mul_add] using H'
    rw [hrel L (left_mem_Icc.mpr hB)]
    change (∫ x in (0:ℝ)..L, u x*ψ x)≤M*(∫ x in (0:ℝ)..L, ψ x) at hI
    have H' := mul_le_mul (show eig≤1+E by linarith [h.eigen_le])
      (hI.trans (mul_le_mul_of_nonneg_left hJ hM.le)) (intervalIntegral.integral_nonneg hL0
        (fun t ht => hposF t ht.1)) (by linarith : 0≤1+E)
    linarith only [H']
  have hwr (x : ℝ) (hx : x∈Icc L B) : u x*ψ x≤C*exp (-x)*W x := by
    have hx0 := hL0.trans hx.1
    have he : c*exp 1*exp (-x)≤1 := by
      conv_lhs => lhs; lhs; rw [← Real.exp_log hc]
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
      linarith [le_max_right (preparationRadius c E) (1+log c),hx.1]
    have hu := cap_flank_ratio hc hqp (h1.trans hx.1) hx.2 he hs
    have hp := mul_le_mul_of_nonneg_right hu (h.nonneg x hx0)
    have h_neg := mul_nonpos_of_nonneg_of_nonpos (hx0.trans (hs.lower_bounds hv0 x hx0).1) (hdown x hx)
    have hW : v x*ψ x≤W x := by dsimp [W,u] at *; linarith
    exact hp.trans ((by dsimp [C]; ring : (2*(c*exp 1)*exp (-x)*v x)*ψ x=C*exp (-x)*(v x*ψ x)) ▸
      mul_le_mul_of_nonneg_left hW (mul_nonneg hC.le (exp_pos _).le))
  have hww := cap_wronskian_flank_bound h.eigen_pos.le hC.le
    (W:=W) (F:=fun x=>u x*ψ x)
    (((hs.v_cont.mono (fun x (hx : x ∈ Icc L B) => hL0.trans hx.1)).mul h.cont.continuousOn).sub
      ((hs.u_cont.mono (fun x (hx : x ∈ Icc L B) => hL0.trans hx.1)).mul h.dcont.continuousOn))
    (fun x hx => (((hs.v_right x (hL0.trans hx.1)).mul (h.deriv x (hL0.trans hx.1)).hasDerivWithinAt).sub
      ((hs.u_right x (hL0.trans hx.1)).mul (heq x ⟨hL0.trans hx.1,hx.2⟩).hasDerivWithinAt)).congr_deriv (by ring))
    hwr hWL0
  have hWH : W L*exp (eig*C*exp (-L))≤H := by
    apply mul_le_mul hWL _ (exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    gcongr
    exact h.eigen_le
  constructor
  · intro x hx
    have hh := (hww x hx).2
    have hupp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWH hC.le) (exp_pos (-x)).le
    exact hh.trans (hupp.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hH.le] : C*H ≤ (1+C)*H) (exp_pos _).le))
  · rw [← hrel B (right_mem_Icc.mpr hB)]
    exact (hww B (right_mem_Icc.mpr hB)).1.trans (hWH.trans (by nlinarith [mul_nonneg hC.le hH.le]))
end ABCFormal.PoschlSeries
