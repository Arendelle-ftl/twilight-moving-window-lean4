import ABCFormal.CrestWeight
import ABCFormal.PoschlConnection
import ABCFormal.PoschlFlux
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Isolate the finite-height crest coefficient in the outgoing pole equation.
Its termwise phase is an Euler product independent of the barrier height. -/
noncomputable section
open Filter Complex
open scoped Topology BigOperators
namespace ABCFormal.PoschlSeries

/-- The entire height dependence of the Gauss coefficients is real and
positive. The momentum dependence is this single finite product. -/
def phaseProduct (p : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (((j:ℂ)+1) / ((j:ℂ)+1-I*p))

theorem coeff_phase (g : ℝ) (p : ℂ) (n : ℕ) :
    coeff g p n=(realCoeff g n:ℂ)*phaseProduct p n := by
  induction n with
  | zero => simp [coeff,realCoeff,phaseProduct]
  | succ n ih =>
    have h : (n:ℂ)+1≠0 := by exact_mod_cast (by positivity : (n:ℝ)+1≠0)
    have hstep : phaseProduct p (n+1)=phaseProduct p n*((n:ℂ)+1)/((n:ℂ)+1-I*p) := by
      simp only [phaseProduct,Finset.prod_range_succ]; ring
    have alg (a b c d e : ℂ) (hd : d≠0) : a*b*c/(d*e)=(a*c/d^2)*(b*d/e) := by
      by_cases he : e=0
      · simp [he]
      · field_simp [hd,he]
    simp only [coeff,realCoeff,ih,hstep,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
    exact alg _ _ _ _ _ h

theorem crest_profile_sum (q : ℝ) (p : ℂ) :
    profile (q^2) p (1/2) = ∑' n, (crestWeight q n:ℂ)*phaseProduct p n := by
  apply tsum_congr
  intro n
  simp only [coeff_phase,crestWeight,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

private theorem factorial_prod (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j:ℂ)+1) = (n.factorial:ℂ) := by
  induction n with
  | zero => simp
  | succ n h => rw [Finset.prod_range_succ,h,Nat.factorial_succ]; push_cast; ring

/-- Exact relation to Euler's finite approximant of Γ(1−ip). -/
theorem phase_euler {p : ℂ} (hp : ‖p‖≤1/2) {n : ℕ} (hn : n≠0) :
    (n:ℂ)^(-(I*p))*phaseProduct p n =
      Complex.GammaSeq (1-I*p) n * (1-I*p+(n:ℂ)) / (n:ℂ) := by
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hd (j : ℕ) : 1-I*p+(j:ℂ) ≠ 0 := by convert den_ne hp j using 1; ring
  have hden : ∏ j ∈ Finset.range n, (1-I*p+(j:ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)
  have he (j : ℕ) : (j:ℂ)+1-I*p=1-I*p+j := by ring
  simp only [Complex.GammaSeq,phaseProduct,Finset.prod_div_distrib,factorial_prod,
    Finset.prod_range_succ,he,sub_eq_add_neg (1:ℂ) (I*p),Complex.cpow_add _ _ hn0,Complex.cpow_one]
  change _ = (((n:ℂ)*(n:ℂ)^(-(I*p)))*(n.factorial:ℂ) /
    ((∏ j ∈ Finset.range n, (1-I*p+(j:ℂ)))*(1-I*p+(n:ℂ))))*(1-I*p+(n:ℂ))/(n:ℂ)
  have alg (x y a b c k : ℂ) (ha:a≠0) (hc:c≠0) (hk:k≠0) :
      x*(y/a) = (k*x*y/(a*c))*c/k := by field_simp
  exact alg _ _ _ 0 _ _ hden (hd n) hn0

/-- Remaining coefficient in the normalized Dirichlet determinant. -/
def crestRatio (g B : ℝ) (p : ℂ) : ℂ :=
  crestConnection g B p (-p) / crestConnection g B p p * Complex.exp (4*I*p*B)

theorem normalized_determinant {g : ℝ} (hg : 0≤g) {p : ℂ} (hp : ‖p‖≤1/2) (B : ℝ)
    (hC : crestConnection g B p p ≠ 0) :
    (2*I*p)*rightJost g B p 0 * Complex.exp (2*I*p*B) / crestConnection g B p p =
      crestRatio g B p * reflectedFactor g B p - reflectedFactor g B (-p) := by
  rw [determinant_connection hg hp,crestRatio]
  have h1 : Complex.exp (I*p*(2*B))*Complex.exp (2*I*p*B)=Complex.exp (4*I*p*B) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (I*(-p)*(2*B))*Complex.exp (2*I*p*B)=1 := by
    rw [← Complex.exp_add,show I*(-p)*(2*(B:ℂ))+2*I*p*B=0 by ring,Complex.exp_zero]
  have alg (a b x y e f h t : ℂ) (hb : b≠0) (h₁ : e*h=t) (h₂ : f*h=1) :
      (a*e*x-b*f*y)*h/b = a/b*t*x-y := by
    rw [show (a*e*x-b*f*y)*h = a*(e*h)*x-b*(f*h)*y by ring,h₁,h₂]
    field_simp
  exact alg _ _ _ _ _ _ _ _ hC h1 h2

end ABCFormal.PoschlSeries
