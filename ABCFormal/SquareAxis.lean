import ABCFormal.Square
import Twilight.TransferBounds
import Mathlib.Topology.MetricSpace.Thickening

/-! The real transfer matrices have determinant one across every turning
energy. Their Dirichlet boundary column never vanishes. This gives a
zero-free complex strip around each compact subset of the physical axis. -/
noncomputable section
open Filter Set Twilight
open scoped Topology
namespace ABCFormal.Square

theorem well_real (s x e : ℝ) : well s x (e:ℂ) = (barrierSine (s^2-e) x : ℂ) := by
  rw [well,← Complex.ofReal_pow,← Complex.ofReal_sub,
    energyBarrierSine_eq _ (complexBarrierMomentum_sq _),complexBarrierMomentum_sine]

theorem wellD_real (s x e : ℝ) : wellD s x (e:ℂ) = (barrierCosine (s^2-e) x : ℂ) := by
  rw [wellD,← Complex.ofReal_pow,← Complex.ofReal_sub,
    energyBarrierCosine_eq _ (complexBarrierMomentum_sq _),complexBarrierMomentum_cosh]

private theorem transfer_column {a b c d r t : ℝ}
    (h1 : c^2-r*d^2=1) (h0 : b^2-t*a^2=1) :
    c*a+d*b≠0 ∨ r*d*a+c*b≠0 := by
  by_contra! H
  obtain ⟨hu,hv⟩ := H
  have ha : a = 0 := by linear_combination c*hu-d*hv-a*h1
  have hb : b = 0 := by linear_combination c*hv-r*d*hu-b*h1
  simp [ha,hb] at h0

theorem delta_pos_real {s β L e : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L)
    (he : 0 ≤ e) : 0 < (delta s β L e).re := by
  rcases he.eq_or_lt with h|he
  · subst e
    rw [Complex.ofReal_zero,delta_zero hb.ne',← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_pos (slope_pos hs hb hL)
  let a := barrierSine (s^2-e) 1
  let b := barrierCosine (s^2-e) 1
  let c := barrierCosine (β^2-e) L
  let d := barrierSine (β^2-e) L
  let r := β^2-e
  let u := c*a+d*b
  let v := r*d*a+c*b
  have hcast : delta s β L e = (↑(v^2+e*u^2):ℂ) := by
    simp only [delta,U,V,well_real,wellD_real]
    dsimp [u,v,a,b,c,d,r]
    push_cast
    rfl
  rw [hcast,Complex.ofReal_re]
  have hn : u≠0 ∨ v≠0 := transfer_column (barrier_transfer_identity (β^2-e) L)
    (barrier_transfer_identity (s^2-e) 1)
  rcases hn with hn|hn
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos he (sq_pos_of_ne_zero hn))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (mul_nonneg he.le (sq_nonneg _))

theorem delta_ne_real {s β L e : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L)
    (he : 0 ≤ e) : delta s β L e ≠ 0 := by
  intro hz
  have h := delta_pos_real hs hb hL he
  rw [hz,Complex.zero_re] at h
  exact h.false

/-- A uniform lower bound for the real part throughout a short strip around
[0,R], uniform in both energy coordinates at fixed geometry. -/
theorem delta_compact_strip {s β L : ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hL : 0 < L)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ c d : ℝ, 0<c ∧ 0<d ∧ ∀ z : ℂ, z.re ∈ Icc 0 R → |z.im| ≤ d →
      c < (delta s β L z).re := by
  let K := Complex.ofReal '' Icc 0 R
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hcont : Continuous (fun z => (delta s β L z).re) :=
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr (fun z => (delta_analytic ..).continuousAt))
  have hKne : K.Nonempty := (Set.nonempty_Icc.mpr hR).image _
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  obtain ⟨x,hx,rfl⟩ := hw
  let c := (delta s β L x).re/2
  have hc : 0<c := half_pos (delta_pos_real hs hb hL hx.1)
  have hsub : K ⊆ {z : ℂ | c < (delta s β L z).re} := by
    exact fun z hz => lt_of_lt_of_le (half_lt_self (delta_pos_real hs hb hL hx.1)) (hmin hz)
  obtain ⟨d,hd,hd'⟩ := hK.exists_cthickening_subset_open (isOpen_lt continuous_const hcont) hsub
  refine ⟨c,d,hc,hd,?_⟩
  intro z hz him
  apply hd'
  apply Metric.mem_cthickening_of_dist_le z (z.re:ℂ) d K ⟨z.re,hz,rfl⟩
  have eq : z-(z.re:ℂ) = (z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp
  simpa only [dist_eq_norm,eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using him

end ABCFormal.Square
