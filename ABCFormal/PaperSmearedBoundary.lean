import ABCFormal.PaperKernelBoundary

/-! Boundary values acting on compact continuous sources and tested by
compact continuous detector functions. -/
noncomputable section
namespace ABCFormal.PaperMeasurableTransfer
open Complex Filter Set MeasureTheory Twilight MovingBoundary
open scoped Topology Interval ENNReal ComplexConjugate

private theorem wave_joint {Q : ℝ → ℝ} (hQ : Continuous Q) (u : ℂ × ℂ) :
    Continuous (fun w : ℂ × ℝ => (column hQ (w.1^2) u).y w.2) ∧
    Continuous (fun w : ℂ × ℝ => (column hQ (w.1^2) u).slope w.2) := by
  have H := (gauge_transfer_continuous hQ u).comp
    (((continuous_fst (X:=ℂ) (Y:=ℝ)).pow 2).prodMk continuous_snd)
  exact ⟨H.fst, ((Complex.continuous_ofReal.comp hQ).comp continuous_snd |>.mul H.fst).add H.snd⟩

private theorem spatial_numerator {Q : ℝ → ℝ} (hQ : Continuous Q) (b : ℝ) :
    let c := fun p : ℂ => column hQ (p^2) (1,0)
    let s := fun p : ℂ => column hQ (p^2) (0,1)
    let F := fun p => PaperGreenAlgebra.F ((s p).y b) ((s p).slope b) p
    let H := fun p => PaperGreenAlgebra.H ((c p).y b) ((c p).slope b) p
    let N := fun w : (ℂ × ℝ) × ℝ => (s w.1.1).y (min w.1.2 w.2) *
        (F w.1.1 * (c w.1.1).y (max w.1.2 w.2) + H w.1.1 * (s w.1.1).y (max w.1.2 w.2))
    Continuous F ∧ Continuous N := by
  let P : (ℂ × ℝ) × ℝ → ℂ := fun w => w.1.1
  let X : (ℂ × ℝ) × ℝ → ℝ := fun w => w.1.2
  let Y : (ℂ × ℝ) × ℝ → ℝ := Prod.snd
  have cp : Continuous P := continuous_fst.comp continuous_fst
  have cx : Continuous X := continuous_snd.comp continuous_fst
  have cy : Continuous Y := continuous_snd
  have S := wave_joint hQ (0,1)
  have C := wave_joint hQ (1,0)
  have atb : Continuous (fun z : ℂ => (z,b)) := continuous_id.prodMk continuous_const
  have a := continuous_const (y:=I) |>.mul (continuous_id (X:=ℂ))
  let F := ((S.2.comp atb).sub (a.mul (S.1.comp atb)))
  let H := ((a.mul (C.1.comp atb)).sub (C.2.comp atb))
  exact ⟨F, (S.1.comp (cp.prodMk (cx.min cy))).mul (((F.comp cp).mul
    (C.1.comp (cp.prodMk (cx.max cy)))).add ((H.comp cp).mul (S.1.comp (cp.prodMk (cx.max cy)))))⟩

def smeared {Q : ℝ → ℝ} (hQ : Continuous Q) (b R : ℝ) (f g : ℝ → ℂ) (p : ℂ) :=
  ∫ x in (0:ℝ)..R, conj (g x) * ∫ y in (0:ℝ)..R, kernel hQ b p x y * f y

private theorem smeared_ratio_continuous (R : ℝ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (N : ℂ → ℝ → ℝ → ℂ) (F : ℂ → ℂ)
    (cN : Continuous (fun w : (ℂ × ℝ) × ℝ => N w.1.1 w.1.2 w.2)) (cF : Continuous F)
    {p : ℂ} (hF : F p ≠ 0) :
    ContinuousAt (fun t => ∫ x in (0:ℝ)..R, conj (g x) * ∫ y in (0:ℝ)..R, N t x y / F t * f y) p := by
  have cinner := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun z : ℂ × ℝ => fun y => N z.1 z.2 y*f y) (cN.fun_mul (hf.comp continuous_snd)) 0 R
  have couter := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun t : ℂ => fun x => conj (g x)*(∫ y in (0:ℝ)..R, N t x y*f y))
    (((continuous_conj.comp hg).comp continuous_snd).fun_mul cinner) 0 R
  apply (ContinuousAt.div₀ couter.continuousAt cF.continuousAt hF).congr
  filter_upwards with t
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  change conj (g x) * (∫ y in (0:ℝ)..R, N t x y * f y) / F t = _
  rw [mul_div_assoc, ← intervalIntegral.integral_div]
  apply congrArg (fun z : ℂ => conj (g x) * z)
  apply intervalIntegral.integral_congr
  intro y _
  ring

/-- Uniform local control of the resolvent numerator on the two compact
observation intervals gives continuity of the matrix element at every
point of the physical axis with nonvanishing Jost denominator. -/
theorem smeared_continuousAt {Q : ℝ → ℝ} (hQ : Continuous Q) (b R : ℝ)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {p : ℂ}
    (hp : (jost hQ p b).y 0 ≠ 0) : ContinuousAt (smeared hQ b R f g) p := by
  let c := fun t : ℂ => column hQ (t^2) (1,0)
  let s := fun t : ℂ => column hQ (t^2) (0,1)
  let F := fun t => PaperGreenAlgebra.F ((s t).y b) ((s t).slope b) t
  let H := fun t => PaperGreenAlgebra.H ((c t).y b) ((c t).slope b) t
  let N := fun (t : ℂ) (x y : ℝ) => (s t).y (min x y) *
     (F t * (c t).y (max x y) + H t * (s t).y (max x y))
  obtain ⟨cF,cN⟩ := spatial_numerator hQ b
  change Continuous F at cF
  change Continuous (fun w : (ℂ × ℝ) × ℝ => N w.1.1 w.1.2 w.2) at cN
  have H0 : F p ≠ 0 := by rwa [← show (jost hQ p b).y 0 = F p from (jost_data hQ p b).2.2]
  have hk (t : ℂ) (x y : ℝ) : kernel hQ b t x y = N t x y / F t := kernel_eq_ordered hQ b t x y
  have hs : smeared hQ b R f g = fun t => ∫ x in (0:ℝ)..R, conj (g x) *
      ∫ y in (0:ℝ)..R, N t x y / F t * f y := by
    funext t
    simp only [smeared, hk]
  rw [hs]
  exact smeared_ratio_continuous R hf hg N F cN cF H0

end ABCFormal.PaperMeasurableTransfer
