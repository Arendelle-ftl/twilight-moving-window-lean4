import ABCFormal.ProfileCapGreenModel

/-! Variation of constants for a half-line Green source. The two moving
integration endpoints cancel at first order. At second order the Wronskian
creates the inhomogeneous source with its physical sign. -/
noncomputable section
namespace ABCFormal.MovingGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileCapGreen
open scoped Topology Interval

def left (s f : ℝ → ℂ) (x : ℝ) := ∫ y in (0:ℝ)..x, s y * f y
def right (o f : ℝ → ℂ) (b : ℝ) (tail : ℂ) (x : ℝ) :=
  (∫ y in x..b, o y * f y) + tail

private theorem left_deriv {s f : ℝ → ℂ} (hs : Continuous s) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (left s f) (s x * f x) x :=
  intervalIntegral.integral_hasDerivAt_right ((hs.mul hf).intervalIntegrable _ _)
    (hs.mul hf).aestronglyMeasurable.stronglyMeasurableAtFilter (hs.mul hf).continuousAt

private theorem right_deriv {o f : ℝ → ℂ} (ho : Continuous o) (hf : Continuous f)
    (b : ℝ) (tail : ℂ) (x : ℝ) :
    HasDerivAt (right o f b tail) (-(o x * f x)) x :=
  (intervalIntegral.integral_hasDerivAt_left ((ho.mul hf).intervalIntegrable _ _)
    (ho.mul hf).aestronglyMeasurable.stronglyMeasurableAtFilter (ho.mul hf).continuousAt).add_const _

/-- A forced solution with the right-hand trace convention at finite jumps. -/
structure Forced (V : ℝ → ℝ) (z : ℂ) (f : ℝ → ℂ) where
  y : ℝ → ℂ
  v : ℝ → ℂ
  cy : Continuous y
  cv : Continuous v
  dy : ∀ x, 0 ≤ x → HasDerivWithinAt y (v x) (Ici x) x
  dv : ∀ x, 0 ≤ x → HasDerivWithinAt v (((V x:ℂ)-z)*y x-f x) (Ici x) x

/-- Green convolution up to the exit, with the exterior ordered integral
supplied by its exact value at the exit. -/
def inside {V : ℝ → ℝ} {z : ℂ} (s o : State V z)
    {f : ℝ → ℂ} (hf : Continuous f) (b : ℝ) (tail : ℂ)
    {F : ℂ} (hF : F ≠ 0) (hW : wedge o s 0 = F) : Forced V z f where
  y x := (o.y x * left s.y f x + s.y x * right o.y f b tail x) / F
  v x := (o.v x * left s.y f x + s.v x * right o.y f b tail x) / F
  cy := ((o.cy.mul (continuous_iff_continuousAt.mpr fun x =>
    (left_deriv s.cy hf x).continuousAt)).add (s.cy.mul (continuous_iff_continuousAt.mpr fun x =>
    (right_deriv o.cy hf b tail x).continuousAt))).div_const _
  cv := ((o.cv.mul (continuous_iff_continuousAt.mpr fun x =>
    (left_deriv s.cy hf x).continuousAt)).add (s.cv.mul (continuous_iff_continuousAt.mpr fun x =>
    (right_deriv o.cy hf b tail x).continuousAt))).div_const _
  dy x _ := ((((o.dy x).mul (left_deriv s.cy hf x).hasDerivWithinAt).add
    ((s.dy x).mul (right_deriv o.cy hf b tail x).hasDerivWithinAt)).div_const _).congr_deriv (by ring)
  dv x hx := by
    have h := (wedge_constant o s hx).trans hW
    dsimp only [wedge] at h
    apply ((((o.dv x).mul (left_deriv s.cy hf x).hasDerivWithinAt).add
      ((s.dv x).mul (right_deriv o.cy hf b tail x).hasDerivWithinAt)).div_const _).congr_deriv
    field_simp [hF]
    linear_combination -(f x)*h

def incident (p : ℂ) (b x : ℝ) := Complex.exp (I*p*((x-b:ℝ):ℂ))
def decay (h b x : ℝ) : ℂ := (Real.exp (-h*(x-b)):ℂ)

theorem incident_deriv (p : ℂ) (b x : ℝ) :
    HasDerivAt (incident p b) (I*p*incident p b x) x := by
  have ha := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).sub_const b)).const_mul (I*p)
  unfold incident
  simpa [Function.comp_def,mul_comm] using ha.cexp

theorem decay_deriv (h b x : ℝ) :
    HasDerivAt (decay h b) (-(h:ℂ)*decay h b x) x := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((((hasDerivAt_id x).sub_const b).const_mul (-h)).exp)
  unfold decay
  simpa [Function.comp_def,mul_comm] using ha

/-- The decaying exterior inverse for an exponentially decaying source.
Setting A=0 gives the exterior solution for compactly supported data. -/
def exterior (p : ℂ) (h b : ℝ) (A C : ℂ) (hz : (h:ℂ)^2+p^2 ≠ 0) :
    Forced (fun _ => 0) (p^2) (fun x => A * decay h b x) := by
  let D := -A / ((h:ℂ)^2+p^2)
  have hD : D*((h:ℂ)^2+p^2) = -A := div_mul_cancel₀ _ hz
  let Y := fun x => C*incident p b x + D*decay h b x
  let V := fun x => (C*(I*p))*incident p b x - (D*(h:ℂ))*decay h b x
  have y' (x : ℝ) : HasDerivAt Y (V x) x :=
    (((incident_deriv p b x).const_mul C).add ((decay_deriv h b x).const_mul D)).congr_deriv (by dsimp [V]; ring)
  have v' (x : ℝ) : HasDerivAt V ((0-(p^2))*Y x - A * decay h b x) x := by
    apply (((incident_deriv p b x).const_mul (C*(I*p))).sub
      ((decay_deriv h b x).const_mul (D*(h:ℂ)))).congr_deriv
    dsimp [Y]
    linear_combination C*p^2*incident p b x*Complex.I_sq + decay h b x*hD
  exact ⟨Y,V,continuous_iff_continuousAt.mpr (fun x => (y' x).continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (v' x).continuousAt),
    fun x _ => (y' x).hasDerivWithinAt,fun x _ => by simpa using (v' x).hasDerivWithinAt (s:=Ici x)⟩

private theorem join_deriv_right {b x : ℝ} {f g : ℝ → ℂ} {A D : ℂ}
    (hf : HasDerivWithinAt f A (Ici x) x) (hg : HasDerivWithinAt g D (Ici x) x) :
    HasDerivWithinAt (ProfileTransfer.join b f g) (if b≤x then D else A) (Ici x) x := by
  by_cases hx : b ≤ x
  · rw [ite_eq_left hx]
    apply hg.congr_of_eventuallyEq
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [ProfileTransfer.join,hx.trans hy]
    simp [ProfileTransfer.join,hx]
  · rw [ite_eq_right hx]
    apply hf.congr_of_eventuallyEq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hx))] with y hy
    simp [ProfileTransfer.join,not_le.mpr hy]
    simp [ProfileTransfer.join,hx]

def splice {U V : ℝ → ℝ} {z : ℂ} {f g : ℝ → ℂ} (b : ℝ)
    (l : Forced U z f) (r : Forced V z g) (hy : l.y b = r.y b) (hv : l.v b = r.v b) :
    Forced (ProfileTransfer.join b U V) z (ProfileTransfer.join b f g) where
  y := ProfileTransfer.join b l.y r.y
  v := ProfileTransfer.join b l.v r.v
  cy := continuous_if_le continuous_const continuous_id r.cy.continuousOn l.cy.continuousOn
    (fun x hx => by simpa [← hx] using hy.symm)
  cv := continuous_if_le continuous_const continuous_id r.cv.continuousOn l.cv.continuousOn
    (fun x hx => by simpa [← hx] using hv.symm)
  dy x hx := join_deriv_right (l.dy x hx) (r.dy x hx)
  dv x hx := by
    have H := join_deriv_right (b:=b) (l.dv x hx) (r.dv x hx)
    by_cases h : b≤x <;> simpa [ProfileTransfer.join,h] using H

end ABCFormal.MovingGreen
