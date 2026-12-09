import ABCFormal.ProfileCapGreen

/-! Jump of the actual matched Green integral of the full cap state. -/
noncomputable section
namespace ABCFormal.ProfileCapGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCap
open scoped Topology Interval

private theorem jump_algebra {f g α β E Q i p u v L J : ℂ}
    (hf : f≠0) (hg : g≠0) (ha : α≠0) (hb : β≠0) (hE : E≠0) (hQ : Q≠0) (hi : i≠0)
    (h : L*(β*g-α*f)=2*i*p*E*α*β*J) :
    (((f*v+u*L/α)/E/f-(g*v+u*L/β)/E/g)/(2*Q*i))=p*(u*J/(Q*(f*g))) := by
  have h1 : ((f*v+u*L/α)/E/f) = v/E + u*L/(α*E*f) := by
    field_simp [ha,hE,hf]
  have h2 : ((g*v+u*L/β)/E/g) = v/E + u*L/(β*E*g) := by
    field_simp [hb,hE,hg]
  rw [h1,h2,add_sub_add_left_eq_sub,div_sub_div _ _
    (mul_ne_zero (mul_ne_zero ha hE) hf) (mul_ne_zero (mul_ne_zero hb hE) hg)]
  rw [div_div,mul_div_assoc',div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hE) hf)
      (mul_ne_zero (mul_ne_zero hb hE) hg)) (mul_ne_zero (mul_ne_zero (by norm_num) hQ) hi))
    (mul_ne_zero hQ (mul_ne_zero hf hg))]
  linear_combination (norm:=ring) Q*f*g*u*E*h

theorem projected_jump {V : ℝ → ℝ} {n u : Column V} {b x h : ℝ} {e p : ℂ} (hx : x∈Icc 0 b)
    (hn : ∀ z, n.y z 0=1 ∧ n.v z 0=0) (hu : ∀ z, u.y z 0=0 ∧ u.v z 0=1)
    (hRobin : u.v e b= -(h:ℂ)*u.y e b) (hdom : |p.im|<h) (he : e≠p^2)
    (hp : wall u b p≠0) (hm : wall u b (-p)≠0) :
    (projected n u b x e h p - projected n u b x e h (-p))/(2*(Real.pi:ℂ)*I) =
      p*(u.y (p^2) x*sourceOverlap u b (p^2) e h /
        ((Real.pi:ℂ)*(wall u b p*wall u b (-p)))) := by
  have hpos : 0<h+p.im := by linarith [(abs_lt.mp hdom).1]
  have hneg : 0<h+(-p).im := by simp;linarith [(abs_lt.mp hdom).2]
  have hmI : (h:ℂ)-I*p≠0 := by intro H; have H' := congrArg re H; simp at H';linarith
  have hpI : (h:ℂ)+I*p≠0 := by intro H; have H' := congrArg re H; simp at H';linarith [(abs_lt.mp hdom).2]
  have hd : ((h:ℂ)-I*p)*((h:ℂ)+I*p)=(h:ℂ)^2+p^2 := by linear_combination -(p^2)*I_sq
  have hden : (h:ℂ)^2+p^2≠0 := hd ▸ mul_ne_zero hmI hpI
  have Hin : CommonModes b (fun t => (V t:ℂ)) (p^2) e (u.y (p^2)) (u.v (p^2)) (u.y e) (u.v e) :=
    ⟨(u.cy _).continuousOn,(u.cv _).continuousOn,(u.cy _).continuousOn,(u.cv _).continuousOn,
      fun t _ => ⟨(u.dy _ t).mono Ioi_subset_Ici_self,(u.dv _ t).mono Ioi_subset_Ici_self⟩,
      fun t _ => ⟨(u.dy _ t).mono Ioi_subset_Ici_self,(u.dv _ t).mono Ioi_subset_Ici_self⟩,
      (hu _).1,(hu _).1⟩
  have hh := full_pairing (hx.1.trans hx.2) Hin hRobin hden
  change (e-p^2)*((h:ℂ)^2+p^2)*sourceOverlap u b (p^2) e h=_ at hh
  have hA : (h+I*p)*wall u b (-p)-(h-I*p)*wall u b p =
      2*I*p*((h:ℂ)*u.y (p^2) b+u.v (p^2) b) := by simp [wall];ring
  have hB : ((h:ℂ)^2+e)*u.y e b*((h+I*p)*wall u b (-p)-(h-I*p)*wall u b p)=
      2*I*p*(e-p^2)*((h:ℂ)-I*p)*((h:ℂ)+I*p)*sourceOverlap u b (p^2) e h := by
    rw [hA]
    linear_combination -(2*I*p)*hh + -(2*I*p*(e-p^2)*sourceOverlap u b (p^2) e h)*hd
  rw [projected_eq hx hn hu hRobin hpos he,
    projected_eq hx hn hu hRobin hneg (by simpa using he)]
  simp only [neg_sq,mul_neg,sub_neg_eq_add]
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ej := jump_algebra hp hm hmI hpI (sub_ne_zero.mpr he) hpi I_ne_zero
    (u:=u.y (p^2) x) (v:=u.y e x) hB
  convert ej using 1; ring

end ABCFormal.ProfileCapGreen
