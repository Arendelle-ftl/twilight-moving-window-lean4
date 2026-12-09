import ABCFormal.MovingGreenMatched
import ABCFormal.ProfileStrongInputs

noncomputable section
namespace ABCFormal.MovingGreen
open Complex Set Filter MeasureTheory ProfileTransfer ProfileBasis ProfileWall ProfileCapGreen
open ProfileEndpoint ProfileBox Square
open scoped Topology Interval

private def cosineColumn : Column (fun _ => 0) where
  y := free.v
  v z x := (-z)*free.y z x
  cy := free.cv
  cv z := continuous_const.mul (free.cy z)
  dy z x := by simpa using free.dv z x
  dv z x := by simpa using (free.dy z x).const_mul (-z)
  ay := free.av
  av x z := analyticAt_id.neg.mul (free.ay x z)

private theorem shiftRight {f : ℝ→ℂ} {x a : ℝ} {k : ℂ}
    (hf : HasDerivWithinAt f k (Ici (x-a)) (x-a)) :
    HasDerivWithinAt (fun t => f (t-a)) k (Ici x) x := ProfileWall.shiftd hf

private def transferColumn {U : ℝ→ℝ} (h : FiniteProfile U) (a q : ℝ)
    (L : Column (fun _ => 0)) : Column (fun x => q^2*U (x-a)) where
  y z x := (neumann h q).y z (x-a)*L.y z a + (dirichlet h q).y z (x-a)*L.v z a
  v z x := (neumann h q).v z (x-a)*L.y z a + (dirichlet h q).v z (x-a)*L.v z a
  cy z := ((((neumann h q).cy z).comp (continuous_id.sub continuous_const)).mul continuous_const).add
    ((((dirichlet h q).cy z).comp (continuous_id.sub continuous_const)).mul continuous_const)
  cv z := ((((neumann h q).cv z).comp (continuous_id.sub continuous_const)).mul continuous_const).add
    ((((dirichlet h q).cv z).comp (continuous_id.sub continuous_const)).mul continuous_const)
  dy z x := ((shiftRight ((neumann h q).dy z (x-a))).mul_const _).add
    ((shiftRight ((dirichlet h q).dy z (x-a))).mul_const _)
  dv z x := (((shiftRight ((neumann h q).dv z (x-a))).mul_const _).add
    ((shiftRight ((dirichlet h q).dv z (x-a))).mul_const _)).congr_deriv (by ring)
  ay x z := (((neumann h q).ay (x-a) z).mul (L.ay a z)).add (((dirichlet h q).ay (x-a) z).mul (L.av a z))
  av x z := (((neumann h q).av (x-a) z).mul (L.ay a z)).add (((dirichlet h q).av (x-a) z).mul (L.av a z))

private def matchedCosine (B : ProfileModel.Barrier) (q : ℝ) : Column (potential B.U B.a q) :=
  joinColumn B.a cosineColumn (transferColumn B.finite B.a q cosineColumn)
    (fun z => by simp [transferColumn,(neumann_initial B.finite q z).1,(dirichlet_initial B.finite q z).1])
    (fun z => by simp [transferColumn,(neumann_initial B.finite q z).2,(dirichlet_initial B.finite q z).2])

private theorem matched_unique (B : ProfileModel.Barrier) (q : ℝ) (p : ℂ) {x : ℝ} (hx : 0≤x) :
    (B.greenBasis q).y (p^2) x = (matchedCosine B q).y (p^2) x ∧
    (B.greenBasis q).v (p^2) x = (matchedCosine B q).v (p^2) x := by
  let z := p^2
  have ho := ProfileWall.regular_wall B.finite B.well_pos q z
  have h := represent (state (B.greenBasis q) z) (state (B.regular q) z)
    (state (matchedCosine B q) z) (B.greenBasis_initial q z) ho hx
  have h0 : (matchedCosine B q).y z 0=1 ∧ (matchedCosine B q).v z 0=0 := by
    simp [matchedCosine,joinColumn,ProfileTransfer.join,not_le.mpr B.well_pos,cosineColumn,free,z,
      cosine_energy,mode_energy,mode]
  simpa [state,h0.1,h0.2] using And.intro h.1.symm h.2.symm

theorem outgoing_well (B : ProfileModel.Barrier) (q : ℝ) (p : ℂ) {x : ℝ} (hx : x∈Ico 0 B.a) :
    (outgoing (B.greenBasis q) (B.regular q) (B.a+B.d) p).y x =
      B.jost q p * Complex.cos (p*x) + B.spatialSlope q p * mode p x := by
  have hb := B.width_pos.le
  have h₀ := matched_unique B q p hx.1
  have h₁ := matched_unique B q p (add_nonneg B.well_pos.le hb)
  have he₁ : (matchedCosine B q).y (p^2) (B.a+B.d) =
      (neumann B.finite q).y (p^2) B.d*Complex.cos (p*B.a) +
        (dirichlet B.finite q).y (p^2) B.d*((-(p^2))*mode p B.a) := by
    simp [matchedCosine,joinColumn,ProfileTransfer.join,le_add_of_nonneg_right hb,transferColumn,
      cosineColumn,free,cosine_energy,mode_energy]
  have he₂ : (matchedCosine B q).v (p^2) (B.a+B.d) =
      (neumann B.finite q).v (p^2) B.d*Complex.cos (p*B.a) +
        (dirichlet B.finite q).v (p^2) B.d*((-(p^2))*mode p B.a) := by
    simp [matchedCosine,joinColumn,ProfileTransfer.join,le_add_of_nonneg_right hb,transferColumn,
      cosineColumn,free,cosine_energy,mode_energy]
  have hmode : p*mode p B.a=Complex.sin (p*B.a) := by
    by_cases hp : p=0
    · simp [hp]
    · rw [mode_eq hp]; field_simp
  have hH : originSlope (B.greenBasis q) (B.a+B.d) p = B.spatialSlope q p := by
    rw [originSlope,h₁.1,h₁.2,he₁,he₂]
    dsimp [ProfileModel.Barrier.spatialSlope,ProfilePole.spatialSlope,ProfileModel.Barrier.transfer,
      ProfileBasis.entries,ProfilePole.wellV]
    linear_combination p*((dirichlet B.finite q).v (p^2) B.d -
      I*p*(dirichlet B.finite q).y (p^2) B.d)*hmode
  have hs := (regular_well B.finite hx.2 q (p^2)).1
  simp only [outgoing,hH,h₀.1,matchedCosine,joinColumn,ProfileTransfer.join,ite_eq_right (not_le_of_gt hx.2),
    cosineColumn,free,ProfileModel.Barrier.regular,hs,cosine_energy,mode_energy]
  have hw : wall (regular B.finite B.a q) (B.a+B.d) p = B.jost q p := B.full_wall q p
  rw [hw]

/-- The preparation is the normalized Dirichlet sine up to the well wall
and vanishes throughout the barrier and the exterior. -/
def boxInput (a x : ℝ) : ℂ := if x≤a then (box a x:ℂ) else 0

theorem boxInput_cont {a : ℝ} (ha : 0<a) : Continuous (boxInput a) := by
  apply continuous_if_le continuous_id continuous_const
    (Complex.continuous_ofReal.comp (continuous_box _)).continuousOn continuous_const.continuousOn
  intro x hx
  change x=a at hx
  subst x
  change ((box a a:ℝ):ℂ)=0
  simp [box,freq_mul ha]

set_option maxHeartbeats 900000 in
theorem ordered_box (B : ProfileModel.Barrier) (q : ℝ) (p : ℂ) (h : ℝ)
    {x : ℝ} (hx : x∈Ico 0 B.a) :
    ordered B q p (boxInput B.a) h x = green B.a x (B.jost q) (B.spatialSlope q) p := by
  let b := B.a+B.d
  let s := state (B.regular q) (p^2)
  let o := outgoing (B.greenBasis q) (B.regular q) b p
  let f := boxInput B.a
  let O := fun y : ℝ => B.jost q p*Complex.cos (p*(y:ℂ))+B.spatialSlope q p*mode p y
  have hs (y : ℝ) (hy : y∈Ico 0 B.a) : s.y y=mode p y := by
    rw [←mode_energy]; exact (regular_well B.finite hy.2 q (p^2)).1
  have ho (y : ℝ) (hy : y∈Ico 0 B.a) : o.y y=O y := outgoing_well B q p hy
  have hf : Continuous f := boxInput_cont B.well_pos
  have hR : (∫ y in x..b, o.y y*f y)=∫ y in x..B.a, o.y y*f y := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      ((o.cy.fun_mul hf).intervalIntegrable x B.a) ((o.cy.fun_mul hf).intervalIntegrable B.a b)]
    have hz : (∫ y in B.a..b, o.y y*f y)=0 := by
      rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right B.width_pos.le)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [f,boxInput,not_le_of_gt hy.1]
    rw [hz,add_zero]
  have hf' : f b=0 := by simp [f,b,boxInput,not_le_of_gt (lt_add_of_pos_right _ B.width_pos)]
  let G := fun y : ℝ => mode p (min x y)*O (max x y)*(box B.a y:ℂ)
  have hM : Continuous (mode p) := mode_joint.comp (continuous_const.prodMk continuous_id)
  have hcos : Continuous (fun y : ℝ => Complex.cos (p*(y:ℂ))) :=
    Complex.continuous_cos.comp (continuous_const.fun_mul Complex.continuous_ofReal)
  have hO : Continuous O := (continuous_const.fun_mul hcos).fun_add (continuous_const.fun_mul hM)
  have hG : Continuous G := ((hM.comp (continuous_const.min continuous_id)).fun_mul
    (hO.comp (continuous_const.max continuous_id))).fun_mul (Complex.continuous_ofReal.comp (continuous_box _))
  have hL : (∫ y in (0:ℝ)..x, G y)=o.y x*left s.y f x := by
    rw [left,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    have hya := hy.2.trans_lt hx.2
    simp [G,min_eq_right hy.2,max_eq_left hy.2,hs y ⟨hy.1,hya⟩,ho x hx,f,boxInput,hya.le]
    ring
  have hU : (∫ y in x..B.a, G y) = s.y x*(∫ y in x..B.a, o.y y*f y) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ y : ℝ ∂volume, y≠B.a := by simp [ae_iff]
    filter_upwards [hn] with y hne hy
    rw [uIoc_of_le hx.2.le] at hy
    have hya := lt_of_le_of_ne hy.2 hne
    simp [G,min_eq_left hy.1.le,max_eq_right hy.1.le,hs x hx,ho y ⟨hx.1.trans hy.1.le,hya⟩,
      f,boxInput,hy.2,mul_assoc]
  change (o.y x*left s.y f x+s.y x*right o.y f b (f b/_) x) / _ = (∫ y in (0:ℝ)..B.a,G y)/_
  rw [right,hf',zero_div,add_zero,hR,B.full_wall,←hL,←hU,
    intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  rfl
end ABCFormal.MovingGreen
