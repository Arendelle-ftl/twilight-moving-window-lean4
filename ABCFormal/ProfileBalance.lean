import ABCFormal.Action

/-! The ground-state overlap, including its arbitrary normalization,
cancels in the ratio of pole and threshold amplitudes. The width
and threshold strength are scaled with the same zero-energy transfer
entry K. No logarithmic suppression of either observable is assumed. -/
noncomputable section
namespace ABCFormal.ProfileBalance
open Filter
open scoped Topology

def poleAmplitude (P J : ℝ) := P*J
def tailAmplitude (T J F : ℝ) := T*J/F^2

theorem scaled_log {ι : Type*} {l : Filter ι} {S K v : ι → ℝ} {c : ℝ}
    (hc : 0<c) (hS : Tendsto S l atTop) (hK : ∀ᶠ i in l, 0<K i)
    (hact : Tendsto (fun i => Real.log (K i)/S i) l (𝓝 1))
    (h : Tendsto (fun i => v i / K i^2) l (𝓝 c)) :
    Tendsto (fun i => Real.log (v i)/S i) l (𝓝 2) := by
  have hp := h.eventually (lt_mem_nhds hc)
  have H := (ABCFormal.Action.log_over_scale_of_pos_limit hc h hS).add
    (hact.const_mul 2)
  norm_num at H
  apply H.congr'
  filter_upwards [hp,hK] with i hv hk
  have hvi : 0 < v i := (div_pos_iff_of_pos_right (sq_pos_of_pos hk)).mp hv
  rw [Real.log_div hvi.ne' (pow_ne_zero _ hk.ne'),Real.log_pow]
  ring

/-- K is the Neumann-to-slope entry of the zero-energy transfer matrix, F is
the wall Jost value at threshold, and P is the norm of the pole factor
before multiplication by the source transform. Only the ratio of the two
source projections is needed. This allows unnormalized cap eigenfunctions. -/
theorem from_transfer {ι : Type*} {l : Filter ι} {S K F γ P Jp Jt : ι → ℝ}
    {f w p j T : ℝ} (hf : f≠0) (hw : 0<w) (hp : 0<p) (hj : 0<j) (hT : 0<T)
    (hS : Tendsto S l atTop) (hK : ∀ᶠ i in l, 0<K i)
    (hact : Tendsto (fun i => Real.log (K i)/S i) l (𝓝 1))
    (hwall : Tendsto (fun i => F i/K i) l (𝓝 f))
    (hwidth : Tendsto (fun i => γ i * K i^2) l (𝓝 w))
    (hpole : Tendsto P l (𝓝 p))
    (hJ : ∀ i, 0≤Jt i)
    (hoverlap : Tendsto (fun i => Jp i/Jt i) l (𝓝 j)) :
    let a := fun i => poleAmplitude (P i) (Jp i)
    let d := fun i => tailAmplitude T (Jt i) (F i)
    (∀ᶠ i in l, ∀ x : ℝ,
      (3<x ∧ a i * Real.exp (-x/2)=d i*(γ i/x)^(3/2:ℝ)) ↔
        x=ABCFormal.Action.lateRoot (ABCFormal.Action.balanceData (a i) (d i) (γ i))) ∧
    Tendsto (fun i => ABCFormal.Action.lateRoot
      (ABCFormal.Action.balanceData (a i) (d i) (γ i))/S i) l (𝓝 10) := by
  dsimp only
  have hγ : Tendsto (fun i => Real.log (1/γ i)/S i) l (𝓝 2) := by
    apply scaled_log (c:=1/w) (one_div_pos.mpr hw) hS hK hact
    simpa only [one_div,div_eq_mul_inv, mul_inv_rev, mul_comm, mul_one, one_mul] using hwidth.inv₀ hw.ne'
  have hA : Tendsto (fun i => ((poleAmplitude (P i) (Jp i)) /
      (tailAmplitude T (Jt i) (F i))) / K i^2) l (𝓝 (p*j*f^2/T)) := by
    apply (((hpole.mul hoverlap).mul (hwall.pow 2)).div_const T).congr
    intro i
    dsimp [poleAmplitude,tailAmplitude]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow]
    ring
  have hTail := scaled_log (div_pos (mul_pos (mul_pos hp hj) (sq_pos_of_ne_zero hf)) hT)
    hS hK hact hA
  have hPhys : ∀ᶠ i in l, 0<poleAmplitude (P i) (Jp i) ∧ 0<tailAmplitude T (Jt i) (F i) ∧ 0<γ i := by
    filter_upwards [hK,hwall.eventually_ne hf,hwidth.eventually (lt_mem_nhds hw),
      hpole.eventually (lt_mem_nhds hp),hoverlap.eventually (lt_mem_nhds hj)] with i hk hF hw' hp' hj'
    have hFi : F i≠0 := (div_ne_zero_iff.mp hF).1
    have hjti : 0<Jt i := lt_of_le_of_ne (hJ i) (fun h => (by simp [← h] at hj' : False))
    have hjpi := (div_pos_iff_of_pos_right hjti).mp hj'
    exact ⟨mul_pos hp' hjpi,div_pos (mul_pos hT hjti) (sq_pos_of_ne_zero hFi),
      (mul_pos_iff_of_pos_right (sq_pos_of_pos hk)).mp hw'⟩
  exact ⟨ABCFormal.Action.eventually_unique_envelope hS (by norm_num) hPhys hTail hγ,
    (ABCFormal.Action.coefficient_ten_iff hS hγ).2 hTail⟩
end ABCFormal.ProfileBalance
