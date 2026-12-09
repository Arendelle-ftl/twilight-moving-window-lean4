import ABCFormal.PoschlMass

/-! Normalizability excludes the growing branch of the constant-potential
cap, fixing the crest Robin datum and the entire exterior eigenfunction. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace ABCFormal.PoschlTeller

theorem capped_decaying_branch {ψ dψ V : ℝ → ℝ} {E B m : ℝ}
    (h : PreparedEnergy ψ dψ V E) (hB : 0≤B) (hm : 0<m)
    (hD : ∀ x, B≤x → HasDerivAt dψ (m^2*ψ x) x) :
    dψ B = -m*ψ B ∧ ∀ x, B≤x → ψ x=ψ B*exp (-(m*(x-B))) := by
  let e := fun x => exp (-(m*(x-B)))
  have integ {a x : ℝ} (ha : a^2=m^2) (hx : B≤x) :
      (dψ x+a*ψ x)*exp (-(a*(x-B))) = dψ B+a*ψ B := by
    have hd (y : ℝ) (hy : y ∈ uIcc B x) : HasDerivAt
        (fun z => (dψ z+a*ψ z)*exp (-(a*(z-B)) )) 0 y := by
      have hb := (uIcc_of_le hx ▸ hy).1
      have hr := (((hasDerivAt_id y).sub_const B).const_mul a).neg.exp
      convert ((hD y hb).add ((h.deriv y (hB.trans hb)).const_mul a)).mul hr using 1
      all_goals first | rfl | (simp only [Pi.add_apply, Pi.neg_apply, id_eq, mul_one]; linear_combination ψ y*exp (-(a*(y-B)))*ha)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=B) (b:=x) hd
      (intervalIntegrable_const (μ:=volume))
    simpa using (sub_eq_zero.mp ((show (0:ℝ)=_ by simpa using hi).symm))
  let A := dψ B + m*ψ B
  let D := dψ B - m*ψ B
  have negBranch {x : ℝ} (hx : B≤x) : dψ x-m*ψ x=D*e x := by
    have hh := integ (a:=-m) (neg_sq _) hx
    have hn : exp (-( -m*(x-B)))=(e x)⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [hn] at hh
    have hnz : e x ≠ 0 := (exp_pos _).ne'
    apply (div_eq_iff hnz).1
    simpa [D,sub_eq_add_neg,div_eq_mul_inv,neg_mul] using hh
  have posBranch {x : ℝ} (hx : B≤x) : A=2*m*ψ x*e x +D*(e x)^2 := by
    have hh := integ (a:=m) rfl hx
    change (dψ x+m*ψ x)*e x=A at hh
    rw [← hh]
    linear_combination (e x)*negBranch hx
  have he : Tendsto e atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right atTop (-B) tendsto_id).const_mul_atTop hm)
  have hψe : Tendsto (fun x => ψ x*e x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun x => (2+|E|)*e x) atTop (𝓝 0) by simpa using he.const_mul (2+|E|))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      exact mul_nonneg (h.nonneg x hx) (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have L := h.point_bound hx
      nlinarith [sq_nonneg (ψ x-1),le_abs_self E,abs_nonneg E]
  have h0 : A=0 := by
    apply tendsto_nhds_unique (f:=fun _ : ℝ => A) (l:=atTop) tendsto_const_nhds
    have hlim := (hψe.const_mul (2*m)).add ((he.pow 2).const_mul D)
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop B] with x hx
    rw [posBranch hx]; ring
  change dψ B + m*ψ B = 0 at h0
  have hv : dψ B = -m*ψ B := by linarith
  refine ⟨hv,?_⟩
  intro x hx
  have ha := integ (a:=m) rfl hx
  rw [h0] at ha
  have h1 := (mul_eq_zero.mp ha).resolve_right (exp_pos _).ne'
  have h2 := negBranch hx
  dsimp [D,e] at h2
  rw [hv] at h2
  apply mul_left_cancel₀ hm.ne'
  linear_combination (-1/2)*h2 + (1/2)*h1

end ABCFormal.PoschlTeller
