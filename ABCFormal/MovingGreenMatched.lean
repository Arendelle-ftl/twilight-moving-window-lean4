import ABCFormal.MovingGreenWeak

/-! The true nonreal resolvent on preparations that are exponential past the
barrier exit. A vanishing exterior amplitude includes the boxed ground mode. -/
noncomputable section
namespace ABCFormal.MovingGreen
open Twilight Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCapGreen
open scoped Topology Interval

private theorem planes_memLp {u : ℝ→ℂ} (hu : Continuous u) {h b : ℝ} (hb : 0≤b)
    (hh : 0<h) {p : ℂ} (hp : 0<p.im) (C D : ℂ)
    (hY : ∀ x, b≤x → u x=C*incident p b x+D*decay h b x) :
    MemLp u 2 halfLineMeasure := by
  have hci : Continuous (fun x => C*incident p b x) := continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x => (incident_deriv p b x).continuousAt)
  have hi (x : ℝ) : ‖C*incident p b x‖=Real.exp (-p.im*(x-b))*‖C‖ := by
    rw [incident,norm_mul,Complex.norm_exp,mul_comm]
    simp [Complex.mul_re,Complex.mul_im]
  have hm := continuous_memLp_two_of_exp_norm_tail hci hb hp (fun x _ => hi x)
  have hd := continuous_memLp_two_of_exp_norm_tail (hu.sub hci) hb hh (C:=‖D‖)
    (fun x hx => by
      rw [Pi.sub_apply,hY x hx,add_sub_cancel_left,decay,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),mul_comm])
  exact (memLp_congr_ae (Eventually.of_forall (fun x => sub_add_cancel (u x) (C*incident p b x)))).mp (hd.add hm)

private theorem match_slope {F s v A L : ℂ} {p : ℂ} {h : ℝ}
    (hF : F≠0) (hW : v-I*p*s=F) (h₁ : (h:ℂ)-I*p≠0) (h₂ : (h:ℂ)^2+p^2≠0) :
    let D := -A / ((h:ℂ)^2+p^2)
    let Y := (L+s*(A/((h:ℂ)-I*p)))/F
    (I*p*L+v*(A/((h:ℂ)-I*p)))/F = (Y-D)*(I*p)-D*h := by
  dsimp only
  have hfac : ((h:ℂ)-I*p)*((h:ℂ)+I*p)=(h:ℂ)^2+p^2 := by linear_combination -(p^2)*Complex.I_sq
  have hD : (-A/((h:ℂ)^2+p^2))*((h:ℂ)+I*p) = -A/((h:ℂ)-I*p) := by
    apply (eq_div_iff h₁).2
    calc
      _ = (-A/((h:ℂ)^2+p^2))*(((h:ℂ)-I*p)*((h:ℂ)+I*p)) := by ring
      _ = -A := by rw [hfac, div_mul_cancel₀ _ h₂]
  have hu : (I*p*L+v*(A/((h:ℂ)-I*p)))/F -
      (L+s*(A/((h:ℂ)-I*p)))/F*(I*p) = A/((h:ℂ)-I*p) := by
    have he : v=F+I*p*s := by linear_combination hW
    rw [he]; field_simp [h₁,hF]; ring
  linear_combination hu+hD

/-- The spatial formula for the well/barrier block of the resolvent. -/
def ordered (B : ProfileModel.Barrier) (q : ℝ) (p : ℂ) (f : ℝ→ℂ) (h x : ℝ) : ℂ :=
  let b := B.a+B.d
  let s := state (B.regular q) (p^2)
  let o := outgoing (B.greenBasis q) (B.regular q) b p
  (o.y x*left s.y f x+s.y x*right o.y f b (f b/((h:ℂ)-I*p)) x) / wall (B.regular q) b p

def prepared (B : ProfileModel.Barrier) (f : ℝ→ℂ) (h : ℝ) :=
  ProfileTransfer.join (B.a+B.d) f (fun x => f (B.a+B.d)*decay h (B.a+B.d) x)

theorem prepared_cont (B : ProfileModel.Barrier) {f : ℝ→ℂ} (hf : Continuous f) (h : ℝ) :
    Continuous (prepared B f h) := by
  have H : Continuous (fun x => f (B.a+B.d)*decay h (B.a+B.d) x) := continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x => (decay_deriv h _ x).continuousAt)
  exact continuous_if_le continuous_const continuous_id H.continuousOn hf.continuousOn
    (fun x hx => by change B.a+B.d=x at hx; subst x; simp [decay])

theorem prepared_memLp (B : ProfileModel.Barrier) {f : ℝ→ℂ} (hf : Continuous f) {h : ℝ}
    (hh : 0<h) : MemLp (prepared B f h) 2 halfLineMeasure := by
  apply continuous_memLp_two_of_exp_norm_tail (prepared_cont B hf h)
    (add_nonneg B.well_pos.le B.width_pos.le) hh (C:=‖f (B.a+B.d)‖)
  intro x hx
  change ‖ProfileTransfer.join _ _ _ x‖=_
  rw [ProfileTransfer.join,ite_eq_left hx,decay,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]

theorem profile_potential_ae (B : ProfileModel.Barrier) (q : ℝ) :
    ProfileTransfer.join (B.a+B.d) (ProfileWall.potential B.U B.a q) (fun _ => 0)
      =ᵐ[halfLineMeasure] MovingEvolution.profilePotential B q := by
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  have hn : ∀ᵐ x : ℝ ∂volume, x ≠ B.a+B.d := by simp [ae_iff]
  filter_upwards [hn] with x hne _
  by_cases hb : B.a+B.d ≤ x
  · have hb' : ¬x≤B.a+B.d := fun H => hne (le_antisymm H hb)
    simp [MovingEvolution.profilePotential,ProfileTransfer.join,hb,hb']
  · have hx := le_of_lt (lt_of_not_ge hb)
    by_cases ha : B.a ≤ x <;>
      simp [MovingEvolution.profilePotential,ProfileTransfer.join,ProfileWall.potential,hb,hx,ha]

/-- The integral kernel constructed from the transfer data is the restriction
of the genuine resolvent of the closed self-adjoint operator. -/
theorem resolvent_inside (B : ProfileModel.Barrier) (q : ℝ) {p : ℂ} (hp : 0<p.im)
    (hz : (p^2).im≠0) (hF : wall (B.regular q) (B.a+B.d) p≠0)
    {f : ℝ→ℂ} (hf : Continuous f) {h : ℝ} (hh : 0<h) :
    let ψ := (prepared_memLp B hf hh).toLp (prepared B f h)
    ∀ᵐ x ∂halfLineMeasure, x<B.a+B.d →
      (MovingEvolution.halfLineResolvent B q (p^2) hz ψ) x = ordered B q p f h x := by
  let b := B.a+B.d
  let n := B.greenBasis q
  let s := state (B.regular q) (p^2)
  let o := outgoing n (B.regular q) b p
  let F := wall (B.regular q) b p
  have hb : 0<b := add_pos B.well_pos B.width_pos
  have hs := ProfileWall.regular_wall B.finite B.well_pos q (p^2)
  have hn := B.greenBasis_initial q (p^2)
  have hW : wedge o s 0=F := by
    simp [o,s,n,F,wedge,outgoing,state,ProfileModel.Barrier.regular,hs.1,hs.2,hn.1]
  have he := exit_data hb.le (B.greenBasis_initial q)
    (ProfileWall.regular_wall B.finite B.well_pos q) p
  change o.y b=1 ∧ o.v b=I*p at he
  have h₁ : (h:ℂ)-I*p≠0 := by
    intro H
    have H' := congrArg Complex.re H
    simp at H'
    linarith
  have h₂ : (h:ℂ)^2+p^2≠0 := by
    intro H
    have H' := congrArg Complex.im H
    rw [←Complex.ofReal_pow,Complex.add_im,Complex.ofReal_im,zero_add,Complex.zero_im] at H'
    exact hz H'
  let A := f b
  let D := -A/((h:ℂ)^2+p^2)
  let l := inside s o hf b (A/((h:ℂ)-I*p)) hF hW
  let C := l.y b-D
  let r := exterior p h b A C h₂
  have hY : l.y b=r.y b := by simp [r,exterior,C,D,incident,decay]
  have hV : l.v b=r.v b := by
    have H := match_slope (F:=F) (s:=s.y b) (v:=s.v b) (p:=p) (A:=A)
      (L:=left s.y f b) hF (by rfl) h₁ h₂
    simpa [r,exterior,C,D,l,inside,right,he.1,he.2,incident,decay] using H
  let u := splice b l r hY hV
  have hm : MemLp u.y 2 halfLineMeasure := by
    apply planes_memLp u.cy hb.le hh hp C D
    intro x hx
    simp [u,splice,ProfileTransfer.join,hx,r,exterior,D]
  have h0 : u.y 0=0 := by
    simp [u,splice,ProfileTransfer.join,not_le.mpr hb,l,inside,left,s,state,ProfileModel.Barrier.regular,hs.1]
  have H := u.resolvent hz h0 (profile_potential_ae B q) hm (prepared_memLp B hf hh)
  change MovingEvolution.halfLineResolvent B q (p^2) hz ((prepared_memLp B hf hh).toLp (prepared B f h)) = hm.toLp u.y at H
  dsimp only
  rw [H]
  filter_upwards [hm.coeFn_toLp] with x hx hxb
  rw [hx]
  change ProfileTransfer.join b l.y r.y x=_
  rw [ProfileTransfer.join,ite_eq_right (not_le_of_gt hxb)]
  rfl
end ABCFormal.MovingGreen
