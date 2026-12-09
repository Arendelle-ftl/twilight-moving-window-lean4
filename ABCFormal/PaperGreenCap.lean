import ABCFormal.PaperGreen
import ABCFormal.MovingGroundVectors
import ABCFormal.ProfilePoleCapPhysical

/-! The normalized released cap state is an eigenvector in the graph of
the actual self-adjoint capped Hamiltonian. -/
noncomputable section
namespace ABCFormal.PaperGreen
open Complex MeasureTheory Set Filter Twilight MovingGreen ProfileModel ProfilePoleCap
open scoped Topology Interval ENNReal ContDiff

private abbrev core (V : ℝ → ℝ) (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure) :=
  (potential V hV).toLinearMap +ᵥ dirichletCoreOperator

theorem graph_of_core_pairing {V : ℝ → ℝ} (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    (u w : HalfLineSpace)
    (hcore : ∀ phi : (core V hV).domain,
      @inner ℂ HalfLineSpace _ w phi = @inner ℂ HalfLineSpace _ u (core V hV phi)) :
    (u, w) ∈ (hamiltonian V hV).graph := by
  let H := hamiltonian V hV
  have hc : IsClosed {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
  have hc0 : dirichletCoreOperator.IsClosable := by
    have he : Twilight.halfLineCoreHamiltonian 0 0 = dirichletCoreOperator := by
      simp [Twilight.halfLineCoreHamiltonian, Twilight.halfLinePotential]
    rw [← he]
    exact Twilight.halfLineCoreHamiltonian_closable 0 0
  have hclos := boundedPerturbation_closable (potential V hV) _ hc0
  have hpair (v : H.domain) :
      @inner ℂ HalfLineSpace _ w v = @inner ℂ HalfLineSpace _ u (H v) := by
    have hg : ((v : HalfLineSpace), H v) ∈ (core V hV).graph.topologicalClosure := by
      rw [hclos.graph_closure_eq_closure_graph, ← hamiltonian_eq_closure]
      exact H.mem_graph v
    apply closure_minimal (t := {r : HalfLineSpace × HalfLineSpace |
      @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2}) ?_ hc hg
    intro r hr
    obtain ⟨g, h1, h2⟩ := (core V hV).mem_graph_iff.mp hr
    change @inner ℂ HalfLineSpace _ w r.1 = @inner ℂ HalfLineSpace _ u r.2
    rw [← h1, ← h2]
    exact hcore g
  have hs := hamiltonian_selfAdjoint V hV
  have he : H.adjoint = H := LinearPMap.isSelfAdjoint_def.mp hs
  have hu : u ∈ H.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists u ⟨w, hpair⟩
  have hh : H.adjoint ⟨u, hu⟩ = w :=
    LinearPMap.adjoint_apply_eq hs.dense_domain ⟨u, hu⟩ hpair
  have hu' : u ∈ H.domain := by simpa only [he] using hu
  exact H.mem_graph_iff.mpr ⟨⟨u, hu'⟩, rfl, ((le_of_eq he).2 rfl).symm.trans hh⟩

/-- The weak Green identity on the smooth Dirichlet core characterizes the
closed differential equation also for solutions whose second derivative
exists almost everywhere. -/
theorem graph_from_green_identity {V : ℝ → ℝ} (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    {z : ℂ} {f y : ℝ → ℂ}
    (hu : MemLp y 2 halfLineMeasure) (hf : MemLp f 2 halfLineMeasure)
    (identity : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → HasCompactSupport g → g 0=0 →
      IntegrableOn (fun x => star (y x)*deriv (deriv g) x -
        star (((V x:ℂ)-z)*y x-f x)*g x) (Ioi 0) →
      (∫ x in Ioi (0:ℝ), star (y x)*deriv (deriv g) x -
        star (((V x:ℂ)-z)*y x-f x)*g x) = 0) :
    (hu.toLp y, z • hu.toLp y + hf.toLp f) ∈ (hamiltonian V hV).graph := by
  apply graph_of_core_pairing
  intro phi
  obtain ⟨g,hg,hc,hg0,hphi,hA⟩ := dirichletCoreOperator_spec phi
  let U := hu.toLp y
  let F := hf.toLp f
  let H := core V hV phi
  let G := (phi : HalfLineSpace)
  have hH : (H : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x => -deriv (deriv g) x+(V x:ℂ)*g x := by
    filter_upwards [Lp.coeFn_add (potential V hV phi) (dirichletCoreOperator phi),
      potential_ae V hV phi, hphi, hA] with x ha hb hd he
    change (potential V hV phi + dirichletCoreOperator phi : HalfLineSpace) x = _
    rw [ha]
    change potential V hV phi x + dirichletCoreOperator phi x = _
    rw [hb,hd,he,add_comm]
  let L := fun x => @inner ℂ ℂ _ ((z • U + F) x) (G x) - @inner ℂ ℂ _ (U x) (H x)
  let D := fun x => star (y x)*deriv (deriv g) x-star (((V x:ℂ)-z)*y x-f x)*g x
  have he : L =ᵐ[halfLineMeasure] D := by
    filter_upwards [Lp.coeFn_add (z • U) F,Lp.coeFn_smul z U,hu.coeFn_toLp,hf.coeFn_toLp,
      hphi,hH] with x h₁ h₂ h₃ h₄ h₅ h₆
    change @inner ℂ ℂ _ ((z • U + F) x) (G x) - @inner ℂ ℂ _ (U x) (H x) = _
    change (z • U + F) x = (z • U) x + F x at h₁
    change (z • U) x = z * U x at h₂
    change U x = y x at h₃
    change F x = f x at h₄
    change G x = g x at h₅
    change H x = _ at h₆
    rw [h₁,h₂,h₃,h₄,h₅,h₆]
    simp only [D,RCLike.inner_apply',star_mul,star_sub,Complex.star_def,
      map_add,map_mul,Complex.conj_ofReal]
    ring
  have hI := (L2.integrable_inner (𝕜:=ℂ) (z • U + F) G).sub (L2.integrable_inner (𝕜:=ℂ) U H)
  apply sub_eq_zero.mp
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜:=ℂ) (z • U + F) G)
    (L2.integrable_inner (𝕜:=ℂ) U H),integral_congr_ae he]
  exact identity hg hc hg0 (hI.congr he)

/-- The spatial weak equation yields graph membership at any complex energy,
including a real cap eigenvalue. -/
theorem forced_graph {V : ℝ → ℝ} (hV : MemLp (fun x => (V x : ℂ)) ∞ halfLineMeasure)
    {z : ℂ} {f : ℝ → ℂ} (u : Forced V z f) (h0 : u.y 0=0)
    (hu : MemLp u.y 2 halfLineMeasure) (hf : MemLp f 2 halfLineMeasure) :
    (hu.toLp u.y, z • hu.toLp u.y + hf.toLp f) ∈ (hamiltonian V hV).graph :=
  graph_from_green_identity hV hu hf (fun {_} => u.green_identity h0)

theorem cappedPotential_memLp (B : Barrier) (vc q : ℝ) :
    MemLp (fun x => (BarrierWave.potential B vc q x : ℂ)) ∞ halfLineMeasure := by
  let b := B.a+B.d
  have hc : MemLp (fun _ : ℝ => ((q^2*vc:ℝ):ℂ)) ∞ halfLineMeasure :=
    memLp_top_const _
  have hp := MovingEvolution.profilePotential_essBounded B q
  have ha := MemLp.piecewise (s:=Ici b) (μ:=halfLineMeasure) measurableSet_Ici.nullMeasurableSet
    (hc.restrict _) (hp.restrict _)
  refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp ha
  by_cases hx : b ≤ x
  · simp [BarrierWave.potential,continueAt, Set.piecewise, b] at hx ⊢
    split_ifs <;> push_cast <;> rfl
  · have hxb : x ≤ B.a+B.d := (lt_of_not_ge hx).le
    by_cases hax : B.a ≤ x <;>
      simp [Set.piecewise, BarrierWave.potential,continueAt,b, hx,
        MovingEvolution.profilePotential,ProfileWall.potential,hax,hxb]

def cappedHamiltonian (B : Barrier) (vc q : ℝ) :=
  hamiltonian (BarrierWave.potential B vc q) (cappedPotential_memLp B vc q)

theorem capped_eigenvector (B : Barrier) {vc : ℝ} {k : ℝ → ℝ} (g : B.CappedGround vc k) :
    ∀ᶠ q in atTop, (cappedVector B vc k q, ((k q ^ 2 : ℝ):ℂ) • cappedVector B vc k q)
      ∈ (cappedHamiltonian B vc q).graph := by
  filter_upwards [g.mode] with q hq
  let e := fun q => (k q)^2
  let h := fun q => rootH vc q (k q)
  let b := B.a + B.d
  let c : ℂ := Real.sqrt (B.capMass e h q)
  let s := B.regular q
  let l : Forced (ProfileWall.potential B.U B.a q) (e q:ℂ) (fun _ => 0) := {
    y := capInput B e h q
    v x := s.v (e q) x / c
    cy := capInput_cont B e h q
    cv := (s.cv _).div_const _
    dy x _ := (s.dy _ x).div_const _
    dv x _ := ((s.dv _ x).div_const c).congr_deriv (by dsimp [capInput,s,c];ring) }
  let A := capInput B e h q b
  let r : Forced (fun _ => q^2*vc) (e q:ℂ) (fun _ => 0) := {
    y x := A * decay (h q) b x
    v x := -(h q:ℂ) * (A * decay (h q) b x)
    cy := continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (decay_deriv (h q) b x).continuousAt)
    cv := continuous_const.mul (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun x => (decay_deriv (h q) b x).continuousAt))
    dy x _ := (((decay_deriv (h q) b x).const_mul A).hasDerivWithinAt).congr_deriv (by ring)
    dv x _ := by
      apply ((((decay_deriv (h q) b x).const_mul A).const_mul (-(h q:ℂ))).hasDerivWithinAt).congr_deriv
      have hh : (h q:ℂ)^2+(e q:ℂ)=((q^2*vc:ℝ):ℂ) := by exact_mod_cast hq.2.2.1
      linear_combination (A*decay (h q) b x)*hh }
  have hm : l.y b = r.y b := by simp [l,r,A,decay]
  have hv : l.v b = r.v b := by
    have he : s.v (e q) b = -(h q:ℂ)*s.y (e q) b := by linear_combination hq.2.2.2.2.1
    simp only [l,r,A,capInput,decay,sub_self,mul_zero,Real.exp_zero,Complex.ofReal_one,mul_one]
    change s.v (e q) b / c = -(h q:ℂ) * (s.y (e q) b / c)
    rw [he]; ring
  let u := splice b l r hm hv
  have U : u.y = prepared B (capInput B e h q) (h q) := rfl
  have h0 : u.y 0 = 0 := by
    have hb : 0 < b := add_pos B.well_pos B.width_pos
    simp [U,prepared,ProfileTransfer.join,not_le.mpr hb,capInput,b,
      Barrier.regular,(ProfileWall.regular_wall B.finite B.well_pos q (e q:ℂ)).1]
  have hf : MemLp (ProfileTransfer.join b (fun _ => (0:ℂ)) (fun _ => 0)) 2 halfLineMeasure := by
    have hz : ProfileTransfer.join b (fun _ => (0:ℂ)) (fun _ => 0) = 0 := by
      funext x; simp [ProfileTransfer.join]
    rw [hz]
    exact MemLp.zero
  have hf0 : hf.toLp _ = 0 := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp,Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx hz
    change (0 : HalfLineSpace) x = (0:ℂ) at hz
    rw [hz]
    simpa [ProfileTransfer.join] using hx
  have hmU : MemLp u.y 2 halfLineMeasure := U ▸ prepared_memLp B (capInput_cont B e h q) hq.2.1
  have hgraph := forced_graph (cappedPotential_memLp B vc q) u h0 hmU hf
  rw [hf0, add_zero] at hgraph
  rw [cappedVector_eq B vc k q hq.2.1]
  exact hgraph

end ABCFormal.PaperGreen
