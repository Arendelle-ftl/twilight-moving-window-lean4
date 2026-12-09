import ABCFormal.PaperOffsetBoxVector
import ABCFormal.PaperOffsetColumns
import ABCFormal.PaperPositiveStone
import ABCFormal.PaperGreenCompact

/-! Identification of the normalized boxed survival amplitude with the
full positive continuum of the translated rectangle. -/
noncomputable section
namespace ABCFormal.PaperOffset
open Complex Filter Set MeasureTheory Twilight Square CapWave MovingEvolution MovingBoundary
open PaperOffsetColumns
open scoped Topology Interval ENNReal

/-- The potential is s² in the unit well and b² in the barrier in the
coordinate with exterior floor zero. -/
def offsetFamily (s b L : ℝ) :=
  DirichletFamily.fixed (PaperOffsetColumns.potential s b L) (potential_bounded s b L)

theorem offsetFamily_nonnegative (s b L : ℝ) (u : (MovingEvolution.closedHalfLineHamiltonian (offsetFamily s b L) 0).domain) :
    0 ≤ (@inner ℂ HalfLineSpace _ (u:HalfLineSpace)
      (MovingEvolution.closedHalfLineHamiltonian (offsetFamily s b L) 0 u)).re := by
  revert u
  unfold offsetFamily
  rw [PaperDirichletFamily.hamiltonian_eq]
  exact PaperGreen.hamiltonian_nonnegative _ _ (.of_forall (potential_nonnegative s b L))

/-- Nonreal physical resolvent, tested twice against the normalized
box vector, at any momentum on the physical sheet. -/
theorem boxed_nonreal_matrix {s b L : ℝ} (hL : 0<L)
    {p : ℂ} (hp : 0<p.im) (hz : (p^2).im≠0) :
    @inner ℂ _ _ boxVec (halfLineResolvent (offsetFamily s b L) 0 (p^2) hz boxVec) =
      boxIntegral s (p^2) (outgoingSlope s b L (p^2) p) := by
  have hp0 : p≠0 := fun h => by simp [h] at hp
  have hw := physical_wall_nonzero s b L hL hp0 hp.le
  have he := regular_exit s b L hL (p^2)
  have hW : ProfileCapGreen.wall (regular s b L) (1+L) p≠0 := by
    simpa only [ProfileCapGreen.wall,he.1,he.2] using hw
  let K := PaperGreen.kernel (companion s b L) (regular s b L) (1+L) p
  have hfree (x : ℝ) (hx : 1+L≤x) : PaperOffsetColumns.potential s b L x=0 := by
    simp [PaperOffsetColumns.potential, ProfileTransfer.join, hx]
  obtain ⟨u,hu,hspace⟩ := PaperGreen.compact_kernel_graph (potential_bounded s b L)
    (companion_initial s b L hL) (regular_initial s b L hL) (by linarith : (0:ℝ)≤1+L)
    hfree hp hW compactBox_continuous compactBox_support
  have heq : halfLineResolvent (offsetFamily s b L) 0 (p^2) hz boxVec = u :=
    PaperDirichletFamily.resolvent_eq_of_graph (potential_bounded s b L) hz hu
  rw [heq]
  let K' := fun x y : ℝ => well s (min x y) (p^2) *
    (wellD s (max x y) (p^2) + outgoingSlope s b L (p^2) p*well s (max x y) (p^2))
  apply boxed_pairing K K' hspace
  intro x hx y hy
  have h := kernel_at_sites s b L hL p hw (.well x) (.well y) hx hy
  change K x y = well s (min x y) (p^2) *
    (wellD s (max x y) (p^2) + outgoingSlope s b L (p^2) p*well s (max x y) (p^2))
  rw [show K x y=capGreen s b L (p^2) p (.well x) (.well y) from h]
  by_cases hxy : x≤y
  · simp [capGreen,CapSite.position,capRegularWave,capCompanionWave,hxy]
  · have hyx := (lt_of_not_ge hxy).le
    simp [capGreen,CapSite.position,capRegularWave,capCompanionWave,hxy,min_eq_right hyx,max_eq_left hyx]

private theorem sheet_matrix (s b L E η : ℝ) (hL : 0<L) (hη : 0<η) (upper : Bool) :
    let p := momentum upper E η
    @inner ℂ _ _ boxVec (totalHalfLineResolvent (offsetFamily s b L) 0
      (energyPoint E (if upper then η else -η)) boxVec) =
      boxIntegral s (p^2) (outgoingSlope s b L (p^2) p) := by
  let p := momentum upper E η
  have sq := momentum_sq upper E hη.le
  have hn : (p^2).im≠0 := by
    change (momentum upper E η ^ 2).im ≠0
    rw [sq]
    cases upper <;> simp [energyPoint,hη.ne']
  dsimp only
  rw [←sq,totalHalfLineResolvent_of_nonreal _ _ _ hn]
  exact boxed_nonreal_matrix hL (momentum_im_pos upper E hη) hn

theorem boxed_nonreal_jump (s b L E η : ℝ) (hL : 0<L) (hη : 0<η) :
    scalarJump (offsetFamily s b L) 0 boxVec boxVec E η =
      let p := momentum true E η
      let m := momentum false E η
      boxIntegral s (p^2) (outgoingSlope s b L (p^2) p) -
        boxIntegral s (m^2) (outgoingSlope s b L (m^2) m) := by
  have ha := sheet_matrix s b L E η hL hη true
  have hb := sheet_matrix s b L E η hL hη false
  unfold scalarJump actualResolventJump
  rw [sub_apply,inner_sub_right]
  simpa only [Bool.false_eq_true,ite_false,ite_true,energyPoint,ofReal_neg,neg_mul,←sub_eq_add_neg] using congrArg₂ (·-·) ha hb

theorem boxed_boundary {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) {E : ℝ} (hE : 0≤E) :
    Tendsto (fun v : ℕ×ℝ => scalarJump (offsetFamily s b L) 0 boxVec boxVec v.2 (stoneHeight v.1))
      (atTop ×ˢ 𝓝 E)
      (𝓝 (2*(Real.pi:ℂ)*I*((Real.sqrt E:ℂ)*(2*survivalFactor s b L E)))) := by
  let M := fun (p : ℂ) => boxIntegral s (p^2) (outgoingSlope s b L (p^2) p)
  have ht : Tendsto (fun v : ℕ×ℝ => (v.2,stoneHeight v.1)) (atTop ×ˢ 𝓝 E) (𝓝 (E,0)) :=
    tendsto_snd.prodMk_nhds (stoneHeight_zero.comp tendsto_fst)
  have side (upper : Bool) : Tendsto (fun v : ℕ×ℝ => M (momentum upper v.2 (stoneHeight v.1)))
      (atTop ×ˢ 𝓝 E) (𝓝 (M (momentum upper E 0))) := by
    let p := momentum upper E 0
    have sq : p^2=(E:ℂ) := by simpa [p,energyPoint] using momentum_sq upper E (η:=0) le_rfl
    have hne : V s b L (p^2)-I*p*U s b L (p^2) ≠0 := sq ▸ physical_wall_boundary hs hb hL E upper
    have hn := outgoingSlope_analytic (s:=s) (b:=b) (L:=L) (p:=p) hne
    have c : ContinuousAt M p := ContinuousAt.comp (g:=fun z : (ℂ × ℂ) => boxIntegral s z.1 z.2)
      (f:=fun k : ℂ => (k^2,outgoingSlope s b L (k^2) k))
      (boxIntegral_continuous s).continuousAt ((continuousAt_id.pow 2).prodMk hn.continuousAt)
    let f := fun v : ℕ×ℝ => (v.2,stoneHeight v.1)
    let k := fun u : ℝ×ℝ => momentum upper u.1 u.2
    have hk := Tendsto.comp (g:=k) (f:=f) ((momentum_continuous upper).tendsto (E,0)) ht
    exact Tendsto.comp (g:=M) (f:=k ∘ f) c.tendsto hk
  have h := (side true).sub (side false)
  have eq (v : ℕ×ℝ) := (boxed_nonreal_jump s b L v.2 (stoneHeight v.1) hL (stoneHeight_pos _)).symm
  have sqr : (Real.sqrt E:ℂ)^2=(E:ℂ) := by exact_mod_cast Real.sq_sqrt hE
  rw [momentum_at_nonneg true hE,momentum_at_nonneg false hE] at h
  simp only [Bool.false_eq_true,ite_false,ite_true,M,neg_sq,sqr] at h
  rw [boxed_jump_real hs hb hL hE] at h
  exact h.congr eq

/-- Whole positive continuum of the normalized box is exactly its
survival matrix element for the shifted open Hamiltonian. -/
theorem boxed_unitary_fourier {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) (t : ℝ) :
    @inner ℂ _ _ boxVec (halfLineUnitaryEvolution (offsetFamily s b L) 0 t boxVec) =
      fullFourier (fun z => energySqrt z*(2*survivalFactor s b L z)) t := by
  apply positive_stone_fourier (offsetFamily s b L) 0 (offsetFamily_nonnegative s b L) boxVec boxVec
    (F:=fun z => 2*survivalFactor s b L z) _ _ (fun _ hE => boxed_boundary hs hb hL hE)
  · intro E he
    have hden := delta_ne_real hs hb hL he
    have ratio (A D : ℂ → ℂ) (p : ℂ) (ha : ContinuousAt A p) (hd : ContinuousAt D p)
        (hne : D p ≠ 0) :
        ContinuousAt (fun z => (2:ℂ)*(A z^2/((Real.pi:ℂ)*D z))) p := by
      have cD : ContinuousAt (fun z => (Real.pi:ℂ)*D z) p := continuousAt_const.fun_mul hd
      have cN : ContinuousAt (fun z => A z^2) p := ha.pow 2
      exact (continuousAt_const (y:=(2:ℂ))).fun_mul
        (ContinuousAt.div₀ cN cD (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hne))
    exact ratio (modeOverlap s) (delta s b L) E (modeOverlap_analytic_all s E).continuousAt
      (delta_analytic s b L E).continuousAt hden
  · obtain ⟨R,C,hR,hC,H⟩ := high_strip_control s b L
    exact ⟨R,C,hR,hC.le,fun E he => (H E he (by simp)).2⟩

/-- Exact t⁻³ᐟ² coefficient for the normalized physical matrix element
in the shifted energy coordinate. -/
theorem boxed_unitary_endpoint {s b L : ℝ} (hs : 0≤s) (hb : 0<b) (hL : 0<L) :
    fourierLead (2*survivalFactor s b L 0) ≠ 0 ∧
      Tendsto (fun t : ℝ => t^(3/2:ℝ) •
        @inner ℂ _ _ boxVec (halfLineUnitaryEvolution (offsetFamily s b L) 0 t boxVec))
      atTop (𝓝 (fourierLead (2*survivalFactor s b L 0))) := by
  have h := full_ground_survival_endpoint hs hb hL
  exact ⟨h.1,h.2.congr (fun t => by rw [boxed_unitary_fourier hs hb hL])⟩

end ABCFormal.PaperOffset
