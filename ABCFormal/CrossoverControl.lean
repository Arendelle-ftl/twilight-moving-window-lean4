import ABCFormal.Action

/-! Stability of a crossover measured from the exact cut. Unlike a
fixed-potential late-time limit, the error bound below is evaluated at the
moving family of observed crossing times. -/
noncomputable section
namespace ABCFormal.Action
open Filter
open scoped Topology

/-- An exact pole/cut equality has the same leading location as the
envelope if the ratio of the exact cut norm to its endpoint asymptote has
subexponential logarithm at that equality. Existence of such an equality
is distinct from this stability assertion. -/
theorem observed_crossing_scale {ι : Type*} {l : Filter ι} {S a d γ X b : ι → ℝ}
    {q w : ℝ} (hS : Tendsto S l atTop) (hpos : 0<2*q+3*w)
    (hp : ∀ᶠ i in l, 0<a i ∧ 0<d i ∧ 0<γ i ∧ 3<X i ∧ 0<b i)
    (heq : ∀ᶠ i in l, a i*Real.exp (-X i/2)=(d i*b i)*(γ i/X i)^(3/2:ℝ))
    (htail : Tendsto (fun i => Real.log (a i/d i)/S i) l (𝓝 q))
    (hwidth : Tendsto (fun i => Real.log (1/γ i)/S i) l (𝓝 w))
    (herr : Tendsto (fun i => Real.log (b i)/S i) l (𝓝 0)) :
    Tendsto (fun i => X i/S i) l (𝓝 (2*q+3*w)) := by
  have ht : Tendsto (fun i => Real.log (a i/(d i*b i))/S i) l (𝓝 q) := by
    have hh := htail.sub herr
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hp] with i hi
    obtain ⟨ha,hd,_,_,hb⟩ := hi
    rw [Real.log_div ha.ne' hd.ne', Real.log_div ha.ne' (mul_pos hd hb).ne',Real.log_mul hd.ne' hb.ne']
    ring
  have hroot := eventually_unique_envelope hS hpos
    (a:=a) (d:=fun i => d i*b i) (γ:=γ)
    (hp.mono (fun _ h => ⟨h.1,mul_pos h.2.1 h.2.2.2.2,h.2.2.1⟩)) ht hwidth
  apply (coefficient_of_two_actions hS hpos ht hwidth).congr'
  filter_upwards [hp,heq,hroot] with i hi he hr
  rw [((hr (X i)).1 ⟨hi.2.2.2.1,he⟩).symm]
end ABCFormal.Action
