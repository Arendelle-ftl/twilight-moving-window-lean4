import ABCFormal.ProfileWallColumn
import ABCFormal.ProfileCapSource
import ABCFormal.ProfileCapExterior

/-! Identification of the cap source transform with one absolute-convergent
half-line spatial integral, including the zero-momentum value. -/
noncomputable section
namespace ABCFormal.ProfileWall
open Set Filter MeasureTheory Complex Square ProfileTransfer Twilight
open scoped Topology Interval

def capState {V : ℝ→ℝ} (T : Column V) (b h : ℝ) (e : ℂ) (x : ℝ) : ℂ :=
  if x≤b then T.y e x else T.y e b*(Real.exp (-(h*(x-b))):ℂ)

private theorem translate_join {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α]
    {F P E : ℝ→α} {b : ℝ} (hb : 0≤b)
    (h₁ : ∀ x≤b, F x=P x) (h₂ : ∀ x>0, F (x+b)=E x)
    (hi : IntervalIntegrable P volume 0 b) (ht : IntegrableOn E (Ioi 0)) :
    IntegrableOn F (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), F x)=(∫ x in (0:ℝ)..b, P x)+∫ x in Ioi (0:ℝ), E x := by
  have he : F =ᵐ[volume.restrict (Ioc 0 b)] P :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) b))).mono fun x hx => h₁ x hx.2
  have hi' : IntegrableOn F (Ioc 0 b) := hi.1.congr he.symm
  let S := fun x : ℝ => x+b
  have emb : MeasurableEmbedding S := (MeasurableEquiv.addRight b).measurableEmbedding
  have mp : MeasurePreserving S volume volume := measurePreserving_add_right _ _
  have se : S ⁻¹' Ioi b = Ioi 0 := by ext x; simp [S]
  have aeT : (F ∘ S) =ᵐ[volume.restrict (Ioi 0)] E :=
    (ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))).mono fun x hx => h₂ x hx
  have hiT := (mp.integrableOn_comp_preimage emb (f:=F) (s:=Ioi b))
  rw [se] at hiT
  have ht' := hiT.mp (ht.congr aeT.symm)
  have eqT := mp.setIntegral_preimage_emb emb F (Ioi b)
  rw [se] at eqT
  have EQ : (∫ x in Ioi b, F x) = ∫ x in Ioi (0:ℝ), E x := eqT.symm.trans (integral_congr_ae aeT)
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hb,integrableOn_union]
    exact ⟨hi',ht'⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi' ht',
      EQ,intervalIntegral.integral_of_le hb,integral_congr_ae he]
    rw [Ioc_union_Ioi_eq_Ioi hb]

/-- The normalization used in the initial state is exactly its half-line
L² norm, including the cap tail. -/
theorem literal_mass {V : ℝ→ℝ} (T : Column V) {b h : ℝ} (hb : 0≤b) (e : ℂ) (hh : 0<h) :
    IntegrableOn (fun x => ‖capState T b h e x‖^2) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), ‖capState T b h e x‖^2) =
    (∫ x in (0:ℝ)..b, ‖T.y e x‖^2) + ‖T.y e b‖^2/(2*h) := by
  let A := T.y e b
  let E := fun y : ℝ => ‖A*(Real.exp (-(h*y)):ℂ)‖^2
  have heq (y : ℝ) : E y = ‖A‖^2*Real.exp ((-(2*h))*y) := by
    dsimp [E]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
      pow_two (Real.exp _),← Real.exp_add]
    congr 2
    ring
  have hI : IntegrableOn E (Ioi 0) := ((integrableOn_exp_mul_Ioi (by linarith : -(2*h)<0) 0).const_mul (‖A‖^2)).congr
    (Eventually.of_forall fun x => (heq x).symm)
  have H := translate_join (F:=fun x => ‖capState T b h e x‖^2) hb
    (P:=fun x => ‖T.y e x‖^2) (E:=E)
    (fun x hx => by simp [capState,hx])
    (fun x hx => by simp [capState,not_le.mpr (show b<x+b by linarith),E,A])
    (((T.cy e).norm.pow 2).intervalIntegrable 0 b) hI
  exact ⟨H.1,H.2.trans (congrArg _ (ProfileModel.Barrier.cap_exterior_mass hh A))⟩

end ABCFormal.ProfileWall

namespace ABCFormal.ProfileModel.Barrier
open Set Filter MeasureTheory ProfileWall
open scoped Interval Topology

/-- Unit normalization for the same prepared state as the capSource integral. -/
theorem capState_unit_mass (B : ProfileModel.Barrier) (e h : ℝ→ℝ) (q : ℝ)
    (hh : 0<h q) (hx : (B.regular q).y (e q) (B.a+B.d)≠0) :
    (∫ x in Ioi (0:ℝ), ‖capState (B.regular q) (B.a+B.d) (h q) (e q) x /
      (Real.sqrt (B.capMass e h q):ℂ)‖^2) = 1 := by
  have hM := B.capMass_pos hh hx
  simp_rw [norm_div,div_pow]
  rw [integral_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hM.le,(literal_mass (B.regular q) (add_pos B.well_pos B.width_pos).le (e q) hh).2]
  exact div_self hM.ne'

end ABCFormal.ProfileModel.Barrier
