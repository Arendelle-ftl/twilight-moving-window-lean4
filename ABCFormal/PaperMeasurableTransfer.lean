import ABCFormal.AnalyticTransfer
import ABCFormal.PaperMeasurablePrimitive
import ABCFormal.PaperGreenAlgebra

/-! Transfer in a bounded measurable potential. Using its primitive Q and the
quasiderivative w=u'-Qu converts the Schrödinger equation to a continuous
trace-zero matrix system. This avoids any continuity assumption on V. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex MeasureTheory Set Filter
open scoped Topology Interval ComplexConjugate

def primitive (V : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, V t

theorem continuous_primitive {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) :
    Continuous (primitive V) :=
  intervalIntegral.continuous_primitive (fun a b => by
    rw [intervalIntegrable_iff]
    exact (hV.integrableOn_isCompact isCompact_uIcc).mono_set Ioc_subset_Icc_self) 0

def system (Q : ℝ → ℝ) (z : ℂ) (x : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  let f := ContinuousLinearMap.fst ℝ ℂ ℂ
  let s := ContinuousLinearMap.snd ℝ ℂ ℂ
  (((Q x : ℂ) • f) + s).prod (((-((Q x : ℂ)^2 + z)) • f) - ((Q x : ℂ) • s))

theorem system_cont {Q : ℝ → ℝ} (cQ : Continuous Q) (z : ℂ) (f : ℝ → ℂ × ℂ)
    (cf : Continuous f) : Continuous (fun x => system Q z x (f x)) :=
  let c := Complex.continuous_ofReal.comp cQ
  ((c.mul cf.fst).add cf.snd).prodMk ((((c.pow 2).add continuous_const).neg.mul cf.fst).sub (c.mul cf.snd))

set_option maxHeartbeats 1200000 in
theorem system_bound {Q : ℝ → ℝ} (cQ : Continuous Q) (R B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ B → ∀ x : ℝ, |x| ≤ R → ∀ u : ℂ × ℂ,
      ‖system Q z x u‖ ≤ K*‖u‖ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-R) R) cQ.continuousOn
  let K := (|M|+1)+(|M|^2+|B|+|M|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro z hz x hx u
  have hq : ‖(Q x:ℂ)‖ ≤ |M| := by
    rw [Complex.norm_real]
    exact (hM x (abs_le.mp hx)).trans (le_abs_self _)
  have a : ‖(Q x:ℂ)*u.1‖ ≤ |M| * ‖u‖ := by
    rw [norm_mul]; exact mul_le_mul hq (norm_fst_le u) (norm_nonneg _) (abs_nonneg _)
  have d : ‖(Q x:ℂ)*u.2‖ ≤ |M| * ‖u‖ := by
    rw [norm_mul]; exact mul_le_mul hq (norm_snd_le u) (norm_nonneg _) (abs_nonneg _)
  have b : ‖-((Q x:ℂ)^2+z)*u.1‖ ≤ (|M|^2+|B|)*‖u‖ := by
    rw [norm_mul,norm_neg]
    apply mul_le_mul _ (norm_fst_le u) (norm_nonneg _) (by positivity)
    apply (norm_add_le ((Q x:ℂ)^2) z).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hq 2) (hz.trans (le_abs_self _))
  have b₁ : |M|+1 ≤ K := le_add_of_nonneg_right (by positivity)
  have b₂ : |M|^2+|B|+|M| ≤ K := le_add_of_nonneg_left (by positivity)
  simp only [system, ContinuousLinearMap.prod_apply, add_apply,
    sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.norm_def]
  refine max_le ?_ ?_
  · calc
      ‖(Q x:ℂ)*u.1+u.2‖ ≤ ‖(Q x:ℂ)*u.1‖+‖u.2‖ := norm_add_le _ _
      _ ≤ |M| * ‖u‖ + ‖u‖ := add_le_add a (norm_snd_le u)
      _ = (|M|+1)*‖u‖ := (add_one_mul _ _).symm
      _ ≤ K*‖u‖ := mul_le_mul_of_nonneg_right b₁ (norm_nonneg u)
  · calc
      ‖-((Q x:ℂ)^2+z)*u.1-(Q x:ℂ)*u.2‖ ≤ ‖-((Q x:ℂ)^2+z)*u.1‖+‖(Q x:ℂ)*u.2‖ := norm_sub_le _ _
      _ ≤ (|M|^2+|B|)*‖u‖+|M| * ‖u‖ := add_le_add b d
      _ = (|M|^2+|B|+|M|)*‖u‖ := (add_mul _ _ _).symm
      _ ≤ K*‖u‖ := mul_le_mul_of_nonneg_right b₂ (norm_nonneg u)

def transfer (Q : ℝ → ℝ) (z : ℂ) (initial : ℂ × ℂ) (x : ℝ) : ℂ × ℂ :=
  ∑' n, picardTerm (system Q z) initial n x

private theorem series_ode {Q : ℝ → ℝ} (cQ : Continuous Q) (z : ℂ) (u : ℂ × ℂ) :
    transfer Q z u 0 = u ∧ ∀ x, HasDerivAt (transfer Q z u) (system Q z x (transfer Q z u x)) x := by
  apply (picard_evolution_local (system Q z) u (system_cont cQ z) _).1
  intro R
  obtain ⟨K,hK,h⟩ := system_bound cQ R ‖z‖
  exact ⟨K,hK,h z le_rfl⟩

/-- y and r = y' − Qy. Both are continuously differentiable even at
discontinuities of the original potential. -/
structure State (Q : ℝ → ℝ) (z : ℂ) where
  y : ℝ → ℂ
  r : ℝ → ℂ
  dy (x : ℝ) : HasDerivAt y ((Q x:ℂ)*y x+r x) x
  dr (x : ℝ) : HasDerivAt r (-((Q x:ℂ)^2+z)*y x-(Q x:ℂ)*r x) x

def column {Q : ℝ → ℝ} (cQ : Continuous Q) (z : ℂ) (u : ℂ × ℂ) : State Q z where
  y x := (transfer Q z u x).1
  r x := (transfer Q z u x).2
  dy x := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x ((series_ode cQ z u).2 x)
  dr x := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x ((series_ode cQ z u).2 x)

theorem column_initial {Q : ℝ → ℝ} (cQ : Continuous Q) (z : ℂ) (u : ℂ × ℂ) :
    (column cQ z u).y 0=u.1 ∧ (column cQ z u).r 0=u.2 :=
  ⟨congrArg Prod.fst (series_ode cQ z u).1, congrArg Prod.snd (series_ode cQ z u).1⟩

def State.slope {Q : ℝ → ℝ} {z : ℂ} (s : State Q z) (x : ℝ) := (Q x:ℂ)*s.y x+s.r x

theorem State.wronskian {Q : ℝ → ℝ} {z : ℂ} (f g : State Q z) (x : ℝ) :
    f.y x*g.r x-f.r x*g.y x=f.y 0*g.r 0-f.r 0*g.y 0 := by
  have h (t : ℝ) : HasDerivAt (fun y => f.y y*g.r y-f.r y*g.y y) 0 t :=
    (((f.dy t).mul (g.dr t)).sub ((f.dr t).mul (g.dy t))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0

theorem column_det {Q : ℝ → ℝ} (cQ : Continuous Q) (z : ℂ) (x : ℝ) :
    let n := column cQ z (1,0)
    let s := column cQ z (0,1)
    n.y x*s.slope x-n.slope x*s.y x=1 := by
  dsimp only
  have H := (column cQ z (1,0)).wronskian (column cQ z (0,1)) x
  obtain ⟨hn,hn'⟩ := column_initial cQ z (1,0)
  obtain ⟨hs,hs'⟩ := column_initial cQ z (0,1)
  simp only [hn,hn',hs,hs',one_mul,zero_mul,sub_zero] at H
  unfold State.slope
  linear_combination H

def State.conjugate {Q : ℝ → ℝ} {z : ℂ} (s : State Q z) : State Q (conj z) where
  y x := conj (s.y x)
  r x := conj (s.r x)
  dy x := by simpa [Function.comp_def] using
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (s.dy x)
  dr x := by simpa [Function.comp_def] using
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (s.dr x)

theorem column_reality {Q : ℝ → ℝ} (cQ : Continuous Q) (E : ℝ) (x : ℝ) :
    let s := column cQ (E:ℂ) (0,1)
    conj (s.y x)=s.y x ∧ conj (s.slope x)=s.slope x := by
  let n := column cQ (E:ℂ) (1,0)
  let s := column cQ (E:ℂ) (0,1)
  let u : State Q (E:ℂ) := {
    y := fun x => conj (s.y x)
    r := fun x => conj (s.r x)
    dy := s.conjugate.dy
    dr := fun x => by simpa [State.conjugate] using s.conjugate.dr x }
  have U : u.y = fun x => conj (s.y x) := by rfl
  have V : u.r = fun x => conj (s.r x) := by rfl
  obtain ⟨hn,hn'⟩ := column_initial cQ (E:ℂ) (1,0)
  obtain ⟨hs,hs'⟩ := column_initial cQ (E:ℂ) (0,1)
  change n.y 0=1 at hn
  change n.r 0=0 at hn'
  change s.y 0=0 at hs
  change s.r 0=1 at hs'
  have W := n.wronskian s x
  have A := u.wronskian s x
  have B := n.wronskian u x
  simp only [U,V,hn,hn',hs,hs',map_one,map_zero,mul_one,mul_zero,sub_zero,sub_self] at W A B
  have hy : conj (s.y x)=s.y x := by linear_combination -(conj (s.y x))*W+n.y x*A+s.y x*B
  have hr : conj (s.r x)=s.r x := by linear_combination -(conj (s.r x))*W+n.r x*A+s.r x*B
  change conj (s.y x)=s.y x ∧ conj (s.slope x)=s.slope x
  exact ⟨hy,by simp [State.slope,hy,hr]⟩

/-- The physical derivative is the quasi-momentum plus Qy. The constructed
wave obeys the original Schrödinger equation almost everywhere. -/
theorem State.schrodinger_ae {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) {z : ℂ}
    (s : State (primitive V) z) :
    (∀ x, HasDerivAt s.y (s.slope x) x) ∧
    ∀ᵐ x, HasDerivAt s.slope (((V x:ℂ)-z)*s.y x) x := by
  refine ⟨s.dy,?_⟩
  filter_upwards [MeasurablePotential.ae_hasDerivAt_primitive hV 0] with x hx
  have hp : HasDerivAt (fun y => (primitive V y:ℂ)) (V x:ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hx
  exact ((hp.mul (s.dy x)).add (s.dr x)).congr_deriv (by ring)

/-- Pointwise Green jump: all columns and their unit Wronskian are computed
from the potential; no spectral data or Wronskian normalization are inputs. -/
theorem measurable_jump {V : ℝ → ℝ} (hV : LocallyIntegrable V volume) (b : ℝ)
    {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    let cQ := continuous_primitive hV
    let n := column cQ ((t^2:ℝ):ℂ) (1,0)
    let s := column cQ ((t^2:ℝ):ℂ) (0,1)
    let G := PaperGreenAlgebra.ordered n.y s.y (n.slope b) (s.slope b) b
    let F := PaperGreenAlgebra.F (s.y b) (s.slope b)
    (G (t:ℂ) x y-G (-(t:ℂ)) x y)/(2*(Real.pi:ℂ)*I) =
      (t:ℂ)*s.y x*s.y y/((Real.pi:ℂ)*F t*F (-(t:ℂ))) := by
  dsimp only
  apply PaperGreenAlgebra.jump
  · exact column_det (continuous_primitive hV) _ b
  · exact (column_reality (continuous_primitive hV) (t^2) b).1
  · exact (column_reality (continuous_primitive hV) (t^2) b).2
  · exact ht

end ABCFormal.PaperMeasurableTransfer
