import ABCFormal.ProfileActionCapRay

/-! Bounds on the displaced energy ray.  The cap boundary pairing cancels one
Jost determinant.  In particular no high-energy bound on an unnormalised
regular solution is required. -/
noncomputable section
namespace ABCFormal.MovingBottom
open Set Filter Complex MeasureTheory ProfileBox ProfileBasis ProfileTransfer ProfileEndpoint
open ProfileModel ProfileModel.Barrier ProfileCap ProfilePoleCap
open scoped Topology Interval

/-- The factor multiplying the Robin form in the normalized cap overlap. -/
def capWeight (B : Barrier) (e h : ℝ → ℝ) (q : ℝ) : ℂ :=
  ((h q : ℂ)^2 + e q) * ((B.regular q).y (e q) (B.a+B.d) /
    (Real.sqrt (B.capMass e h q) : ℂ))

theorem capWeight_bound (B : Barrier) {e h : ℝ → ℝ} {q : ℝ} (hh : 0<h q)
    (hv : (B.regular q).y (e q) (B.a+B.d) ≠ 0) :
    ‖capWeight B e h q‖ ≤ |(h q)^2 + e q| * Real.sqrt (2*h q) := by
  have hn := B.cap_state_unit_mass hh hv
  dsimp only at hn
  rw [cap_exterior_mass hh] at hn
  have h0 := intervalIntegral.integral_nonneg (μ:=volume) (add_pos B.well_pos B.width_pos).le
    (fun (x : ℝ) (_ : x ∈ Icc 0 (B.a+B.d)) => sq_nonneg
      ‖(B.regular q).y (e q) x / (Real.sqrt (B.capMass e h q):ℂ)‖)
  have h1 : ‖(B.regular q).y (e q) (B.a+B.d) / (Real.sqrt (B.capMass e h q):ℂ)‖ ≤
      Real.sqrt (2*h q) := by
    apply Real.le_sqrt_of_sq_le
    have hx := (div_le_iff₀ (by positivity : 0<2*h q)).mp (show
      ‖(B.regular q).y (e q) (B.a+B.d) / (Real.sqrt (B.capMass e h q):ℂ)‖^2/(2*h q) ≤ 1 by linarith)
    simpa using hx
  rw [capWeight,norm_mul,← Complex.ofReal_pow,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem cap_pairing (B : Barrier) {e h : ℝ→ℝ} {q : ℝ}
    (hr : (B.regular q).v (e q) (B.a+B.d)+(h q:ℂ)*(B.regular q).y (e q) (B.a+B.d)=0)
    (z : ℂ) (hz : (h q:ℂ)^2+z ≠ 0) :
    ((e q:ℂ)-z)*((h q:ℂ)^2+z)*B.capEnergy e h q z =
      capWeight B e h q * ((h q:ℂ)*exitY (neumann B.finite q) (dirichlet B.finite q) B.a B.d z +
        exitD (neumann B.finite q) (dirichlet B.finite q) B.a B.d z) := by
  let b := B.a+B.d
  let T := B.regular q
  let e' : ℂ := e q
  let h' : ℂ := h q
  let N : ℂ := Real.sqrt (B.capMass e h q)
  have hR : T.v e' b = -h'*T.y e' b := by dsimp [T,e',h',b]; linear_combination hr
  have H : CommonModes b (fun x => (ProfileWall.potential B.U B.a q x:ℂ))
      z e' (T.y z) (T.v z) (T.y e') (T.v e') :=
    ⟨(T.cy _).continuousOn,(T.cv _).continuousOn,(T.cy _).continuousOn,
      (T.cv _).continuousOn,fun x _ => ⟨(T.dy _ x).mono Ioi_subset_Ici_self,(T.dv _ x).mono Ioi_subset_Ici_self⟩,
      fun x _ => ⟨(T.dy _ x).mono Ioi_subset_Ici_self,(T.dv _ x).mono Ioi_subset_Ici_self⟩,
      (ProfileWall.regular_wall B.finite B.well_pos q z).1,(ProfileWall.regular_wall B.finite B.well_pos q e').1⟩
  have hEq := full_pairing (add_pos B.well_pos B.width_pos).le H hR hz
  have hu : T.y z b = exitY (neumann B.finite q) (dirichlet B.finite q) B.a B.d z := (ProfileWall.regular_exit B.finite B.a B.width_pos.le q z).1
  have hv : T.v z b = exitD (neumann B.finite q) (dirichlet B.finite q) B.a B.d z := (ProfileWall.regular_exit B.finite B.a B.width_pos.le q z).2
  change (e'-z)*(h'^2+z)*sourceOverlap T b z e' (h q)=(h'^2+e')*T.y e' b*(h'*T.y z b+T.v z b) at hEq
  rw [←hu,←hv]
  change (e'-z)*(h'^2+z)*(sourceOverlap T b z e' (h q)/N)=
    ((h'^2+e')*(T.y e' b/N))*(h'*T.y z b+T.v z b)
  linear_combination (norm:=ring) N⁻¹*hEq

/-- An estimate with one inverse determinant and with no inverse momentum.
The latter matters near the moving point z = -2 i Γ. -/
theorem robin_cancel {p h u Y D : ℂ} {H : ℝ}
    (hf : D-I*p*Y ≠ 0) (hg : D+I*p*Y ≠ 0)
    (hf' : ‖(D-I*p*Y)⁻¹‖ ≤ H) (hg' : ‖(D+I*p*Y)⁻¹‖ ≤ H) :
    ‖p*u*(h*Y+D)/((D-I*p*Y)*(D+I*p*Y))‖ ≤ (‖p*u‖+‖h‖*‖u‖)*H := by
  let F := D-I*p*Y
  let G := D+I*p*Y
  have ident : p*u*(h*Y+D)/(F*G) =
      ((p*u-I*(h*u))*F⁻¹+(p*u+I*(h*u))*G⁻¹)/2 := by
    have split {x a b f g : ℂ} (hnf : f ≠ 0) (hng : g ≠ 0) (hx : 2*x = a*g + b*f) :
        x/(f*g) = (a*f⁻¹ + b*g⁻¹)/2 := by
      field_simp [hnf, hng]
      linear_combination hx
    apply split hf hg
    linear_combination (norm := ring) 2*p*u*h*Y*Complex.I_sq
  have hi : ‖I*(h*u)‖ = ‖h‖*‖u‖ := by simp
  change ‖p*u*(h*Y+D)/(F*G)‖ ≤ _
  rw [ident,norm_div]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hs : ‖p*u-I*(h*u)‖ ≤ ‖p*u‖+‖h‖*‖u‖ := by simpa only [hi] using norm_sub_le (p*u) (I*(h*u))
  have ha : ‖p*u+I*(h*u)‖ ≤ ‖p*u‖+‖h‖*‖u‖ := by simpa only [hi] using norm_add_le (p*u) (I*(h*u))
  have hpos : 0 ≤ ‖p*u‖+‖h‖*‖u‖ := by positivity
  have hF := mul_le_mul hs hf' (norm_nonneg _) hpos
  have hG := mul_le_mul ha hg' (norm_nonneg _) hpos
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  dsimp only [F,G]
  linarith only [hF,hG]

/-- A single, fixed integrable majorant for a compact interval and the
E^(-3/2) tail. The cutoff and its integral are independent of q. -/
def majorant (R E : ℝ) := if E ≤ R then (1:ℝ) else E^(-(3/2:ℝ))

theorem majorant_integrable {R : ℝ} (hR : 0 < R) : IntegrableOn (majorant R) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hR.le,integrableOn_union]
  constructor
  · exact ((intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=R) (c:=(1:ℝ))).1).congr_fun
      (fun x hx => by simp [majorant,hx.2]) measurableSet_Ioc
  · apply (integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hR).congr
    exact (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => by
      simp [majorant,not_le.mpr (show R<x from hx)]

theorem integrate_majorant {R A : ℝ} (hR : 0<R) {f : ℝ→ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ E>0, ‖f E‖ ≤ A*majorant R E) :
    IntegrableOn f (Ioi 0) ∧ (∫ E in Ioi (0:ℝ), ‖f E‖) ≤ A * ∫ E in Ioi (0:ℝ), majorant R E := by
  have hint := (majorant_integrable hR).const_mul A
  have hae := (ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi).mono
    (fun E hE => hb E hE)
  have hf := hint.mono' hm hae
  refine ⟨hf,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hf.norm hint hae

end ABCFormal.MovingBottom
