import ABCFormal.PoschlODE

/-! Algebraic outgoing Green kernel and its jump across the two momentum sheets
for the dimensionless Pöschl–Teller half-line. -/

noncomputable section
namespace ABCFormal.PoschlSeries
open Filter Set
open scoped Topology

private structure Sol (a : ℝ → ℂ) (u v : ℝ → ℂ) : Prop where
  du : ∀ x, HasDerivAt u (v x) x
  dv : ∀ x, HasDerivAt v (a x * u x) x

private def wr (u v U V : ℝ → ℂ) (x : ℝ) := u x * V x - v x * U x

private theorem Sol.W_const {a u v U V} (hu : Sol a u v) (hU : Sol a U V) (x y : ℝ) :
    wr u v U V x = wr u v U V y := by
  have hd (z : ℝ) : HasDerivAt (wr u v U V) 0 z := by
    refine (((hu.du z).mul (hU.dv z)).sub ((hu.dv z).mul (hU.du z))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x y

private def potential (g B : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  (g / Real.cosh (x-B)^2 : ℝ) - p^2

private def A (g B : ℝ) (p : ℂ) (x : ℝ) := rightJost g B p x
private def D (g B : ℝ) (p : ℂ) (x : ℝ) := rightJostSlope g B p x

private theorem jsol {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B : ℝ) :
    Sol (potential g B p) (A g B p) (D g B p) :=
  ⟨rightJost_hasDerivAt hg hp B, rightJostSlope_hasDerivAt hg hp B⟩

private theorem negjsol {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B : ℝ) :
    Sol (potential g B p) (A g B (-p)) (D g B (-p)) := by
  have he : potential g B (-p) = potential g B p := by funext x; simp [potential]
  rw [← he]
  exact jsol hg (p:=-p) (by simpa using hp) B

private theorem moment_one_zero {g : ℝ} (p : ℂ) : moment 1 g p 0 = 0 := by
  unfold moment
  have ht : term 1 g p 0 = 0 := by
    funext n
    cases n <;> simp [term]
  simp [ht]

private theorem moment_one_cont {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ContinuousAt (moment 1 g p) 0 := by
  obtain ⟨K,hK⟩ := major_bounded hg
  have hK0 : 0 ≤ K := by have h := hK 0; simpa [major] using (zero_le_one.trans h)
  have hc : ContinuousOn (moment 1 g p) {w | ‖w‖ ≤ 1/2} := by
    apply continuousOn_tsum (u := fun n : ℕ => K*((n:ℝ)^1*(1/2 : ℝ)^n))
    · intro n
      exact continuousOn_const.mul (continuousOn_id.pow _)
    · exact (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)).mul_left K
    · intro n w hw
      simp only [term,norm_mul,norm_pow,Complex.norm_natCast,pow_one]
      have h1 := (coeff_bound hg hp n).trans (hK n)
      have h2 := pow_le_pow_left₀ (norm_nonneg w) hw n
      calc
        _ ≤ (n:ℝ)*K * (1/2:ℝ)^n := by gcongr
        _ = _ := by ring
  exact hc.continuousAt (continuous_norm.continuousAt.eventually_le_const (by norm_num))

theorem rightJostSlope_normalized_atTop {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B : ℝ) :
    Tendsto (fun x : ℝ => rightJostSlope g B p x / Complex.exp (Complex.I*p*x))
      atTop (𝓝 (Complex.I*p)) := by
  have hw : Tendsto (fun x : ℝ => (wallArgument B x : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (wallArgument_atTop B)
  have M0 := (profile_spatial_continuousAt_zero hg hp).tendsto.comp hw
  have M1 := (moment_one_cont hg hp).tendsto.comp hw
  have hl := (M0.const_mul (Complex.I*p)).add (((hw.sub_const 1).const_mul 2).mul M1)
  change Tendsto (fun x : ℝ => Complex.exp (Complex.I*p*x) *
    (Complex.I*p * moment 0 g p (wallArgument B x) + (2*((wallArgument B x:ℂ)-1))*
    moment 1 g p (wallArgument B x)) / _) _ _
  simpa [Complex.exp_ne_zero, Function.comp_def, moment_zero, moment_one_zero, profile_spatial_zero] using hl

/-- The outgoing Wronskian on the two sheets, computed at spatial infinity. -/
theorem opposite_jost_W {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2) (B x : ℝ) :
    rightJost g B (-p) x * rightJostSlope g B p x -
      rightJostSlope g B (-p) x * rightJost g B p x = 2*Complex.I*p := by
  have hm : ‖-p‖ ≤ 1/2 := by simpa using hp
  have hl := ((rightJost_normalized_atTop hg hm B).mul
    (rightJostSlope_normalized_atTop hg hp B)).sub
    ((rightJostSlope_normalized_atTop hg hm B).mul (rightJost_normalized_atTop hg hp B))
  have he (t : ℝ) : Complex.exp (Complex.I*(-p)*t) * Complex.exp (Complex.I*p*t) = 1 := by
    rw [← Complex.exp_add, show Complex.I*(-p)*t + Complex.I*p*t = 0 by ring, Complex.exp_zero]
  have hw (t : ℝ) : wr (A g B (-p)) (D g B (-p)) (A g B p) (D g B p) t =
      wr (A g B (-p)) (D g B (-p)) (A g B p) (D g B p) x := (negjsol hg hp B).W_const (jsol hg hp B) t x
  have hlim : Tendsto (fun _ : ℝ => wr (A g B (-p)) (D g B (-p)) (A g B p) (D g B p) x)
      atTop (𝓝 (2 * Complex.I*p)) := by
    convert hl using 1
    · funext t
      rw [← hw t]
      simp only [wr,A,D,← mul_div_mul_comm,he,div_one]
    · congr 1
      ring
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private theorem regsol {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B : ℝ) (hW : wronskian g B p ≠ 0) :
    ∃ v, Sol (potential g B p) (regularValue g B p) v ∧
      regularValue g B p 0 = 0 ∧ v 0 = 1 := by
  obtain ⟨h0,hd,v,hv⟩ := regularValue_spatial_IVP hg hp B hW
  exact ⟨v,⟨fun x => (hv x).1, fun x => (hv x).2⟩, h0, (hv 0).1.unique hd⟩

theorem det_formula {g : ℝ} (hg : 0 ≤ g) {p : ℂ} (hp : ‖p‖ ≤ 1/2)
    (B x : ℝ) (hW : wronskian g B p ≠ 0) :
    (2*Complex.I*p) * regularValue g B p x =
      rightJost g B (-p) 0 * rightJost g B p x - rightJost g B p 0 * rightJost g B (-p) x := by
  obtain ⟨v,hu,hu0,hv0⟩ := regsol hg hp B hW
  have hpW := hu.W_const (jsol hg hp B) x 0
  have hmW := hu.W_const (negjsol hg hp B) x 0
  simp only [wr,A,D,hu0,hv0,zero_mul,one_mul,zero_sub] at hpW hmW
  rw [← opposite_jost_W hg hp B x]
  linear_combination (rightJost g B (-p) x)*hpW - (rightJost g B p x)*hmW

end ABCFormal.PoschlSeries

