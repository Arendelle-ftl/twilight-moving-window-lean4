import ABCFormal.CompactProjection
/-! Full unwindowed physical-continuum Fourier transform for a general
continuous nonnegative compact barrier, projected twice against a nonnegative
C¹ wave on the well. The denominator, strip and decay estimates are derived
from the potential and the given preparation. -/
noncomputable section
namespace ABCFormal.Compact
open Set Complex MeasureTheory Filter
open scoped Topology Interval

private theorem high_density {V : ℝ→ℝ} (hV : Continuous V) {L R : ℝ} (hL : 0≤L) (hLR : L≤R)
    {ψ dψ : ℝ→ℝ} (hc : Continuous ψ) (hd : Continuous dψ)
    (hψ : ∀ x∈Icc 0 L, HasDerivAt ψ (dψ x) x) :
    ∃ R₁ C : ℝ, 1≤R₁ ∧ 0≤C ∧ ∀ z : ℂ, R₁≤z.re → |z.im|≤1 →
      (canonicalTransfer hV).delta R z≠0 ∧
      ‖rootEnergy z*compactSurvival hV R L ψ z‖*(Real.sqrt z.re)^3≤C := by
  let T := canonicalTransfer hV
  obtain ⟨P,K,hP,hK,hT⟩ := T.high_transfer hV (hL.trans hLR)
  obtain ⟨M,hM,hO⟩ := high_overlap hV hL hLR hc hd hψ hK
  have hπ := Real.pi_pos
  refine ⟨P^2,M^2/(Real.pi*(1/K)^2),by nlinarith [sq_nonneg (P-1)],by positivity,?_⟩
  intro z hz hi
  let p := rootEnergy z
  obtain ⟨hp,hsp,hpn,hpi⟩ := high_energy_root hP hz hi
  change p^2=z at hp
  obtain ⟨hv,hf⟩ := hT p hpi hpn
  have hf' := (hT (-p) (by simpa using hpi) (by simpa using hpn)).2
  have hdel : (1/K)^2≤‖T.delta R z‖ := by
    rw [← hp,← T.pair_eq_delta,norm_mul,pow_two]
    exact mul_le_mul hf hf' (by positivity) (norm_nonneg _)
  have hdelpos : 0<‖T.delta R z‖ := lt_of_lt_of_le (by positivity : 0<(1/K)^2) hdel
  have hO' := hO p (hP.trans hpn) hv
  rw [hp] at hO'
  refine ⟨norm_pos_iff.mp hdelpos,?_⟩
  let O := compactOverlap hV L ψ z
  change ‖p*(O^2/((Real.pi:ℂ)*T.delta R z))‖*(Real.sqrt z.re)^3≤_
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hπ]
  calc
    _ ≤ ‖p‖*(‖O‖^2/(Real.pi*‖T.delta R z‖))*‖p‖^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsp 3) (by positivity)
    _ = (‖p‖^2*‖O‖)^2/(Real.pi*‖T.delta R z‖) := by ring
    _ ≤ M^2/(Real.pi*(1/K)^2) := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀
      (by positivity : 0≤‖p‖^2*‖O‖) hO' 2) (by positivity) (mul_le_mul_of_nonneg_left hdel hπ.le)

private theorem compact_zero_free {V : ℝ→ℝ} (T : Transfer V) (hV : ∀ x, 0≤x → 0≤V x)
    {R X : ℝ} (hR : 0≤R) : ∃ d : ℝ, 0<d ∧ ∀ z : ℂ,
      z.re∈Icc 0 X → |z.im|≤d → T.delta R z≠0 := by
  let S := Complex.ofReal '' Icc 0 X
  have hs : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hc : Continuous (T.delta R) := continuous_iff_continuousAt.mpr (fun z => (T.delta_analytic hR z).continuousAt)
  have hop : IsOpen {z : ℂ | T.delta R z ≠0} := isOpen_ne_fun hc continuous_const
  obtain ⟨d,hd,hd'⟩ := hs.exists_cthickening_subset_open hop (by
    rintro _ ⟨x,hx,rfl⟩; exact T.real_delta_ne hV hR hx.1)
  refine ⟨d,hd,?_⟩
  intro z hz hi
  apply hd'
  apply Metric.mem_cthickening_of_dist_le z (z.re:ℂ) d S ⟨z.re,hz,rfl⟩
  have eq : z-(z.re:ℂ)=(z.im:ℂ)*I := by apply Complex.ext <;> simp
  simpa only [dist_eq_norm,eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using hi

/-- With the preparation supported on the integrated well interval, the
exact matched survival density on the whole real continuum has nonzero
t⁻³ᐟ² leading coefficient. The displayed free solution and jump identify
the physical denominator; the energy integral runs from zero to infinity. -/
theorem compact_full_prepared_endpoint {V : ℝ→ℝ} (hV : Continuous V) (hnV : ∀ x, 0≤x → 0≤V x)
    {L R : ℝ} (hL : 0<L) (hLR : L≤R) (hfree : ∀ x, R≤x → V x=0)
    {ψ dψ : ℝ→ℝ} (hψ : Continuous ψ) (hd : Continuous dψ)
    (hψd : ∀ x∈Icc 0 L, HasDerivAt ψ (dψ x) x)
    (hn : ∀ x∈Icc 0 L, 0≤ψ x) (hp : ∃ x∈Ioo 0 L, 0<ψ x) :
    let T := canonicalTransfer hV
    let A := compactSurvival hV R L ψ
    (∀ p x, R≤x → T.outgoing R p x=Complex.exp (I*p*((x:ℂ)-R))) ∧
    (∀ p x y, x∈Icc 0 R → y∈Icc 0 R → T.delta R (p^2)≠0 →
      (T.green R p x y-T.green R (-p) x y)/(2*(Real.pi:ℂ)*I)=p*T.density R x y (p^2)) ∧
    fourierLead (A 0)≠0 ∧
    Tendsto (fun t : ℝ => t^(3/2:ℝ) • fullFourier (fun z => rootEnergy z*A z) t)
      atTop (𝓝 (fourierLead (A 0))) := by
  obtain ⟨free,jump,lead,_⟩ := compact_prepared_endpoint hV hnV hL hLR hfree hψ hn hp
  refine ⟨free,jump,lead,?_⟩
  let T := canonicalTransfer hV
  let A := compactSurvival hV R L ψ
  obtain ⟨X,C,hX,hC,H⟩ := high_density hV hL.le hLR hψ hd hψd
  obtain ⟨D,hD,H'⟩ := compact_zero_free (X:=X) T hnV (hL.le.trans hLR)
  let d := min D 1
  have hd0 : 0<d := lt_min hD zero_lt_one
  let S := Ici 0 ×ℂ Icc (-d) 0
  have him {z : ℂ} (hz : z∈S) : |z.im|≤d := by rw [abs_of_nonpos hz.2.2]; linarith [hz.2.1]
  have an {z : ℂ} (hz : z∈S) : AnalyticAt ℂ A z := by
    have hdel : T.delta R z≠0 := by
      by_cases hl : z.re≤X
      · exact H' z ⟨hz.1,hl⟩ ((him hz).trans (min_le_left ..))
      exact (H z (not_le.mp hl).le ((him hz).trans (min_le_right ..))).1
    exact ((compactOverlap_analytic hV hL.le hψ z).pow 2).div
      (analyticAt_const.mul (T.delta_analytic (hL.le.trans hLR) z)) (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hdel)
  let ρ := fun z => rootEnergy z*A z
  have cρ : ContinuousOn ρ S := fun z hz => ((rootEnergy_regular hz.1).mul (an hz).continuousAt).continuousWithinAt
  have dρ : DifferentiableOn ℂ ρ (Ioi 0 ×ℂ Ioo (-d) 0) := by
    intro z hz
    have hsz : z∈S := ⟨(show 0<z.re from hz.1).le,hz.2.1.le,hz.2.2.le⟩
    exact ((differentiableAt_id.cpow_const (c:=(1/2:ℂ)) (Or.inl hz.1)).mul (an hsz).differentiableAt).differentiableWithinAt
  let f := fun s : ℝ => ((-s:ℝ):ℂ)*I
  have cf : Continuous f := (Complex.continuous_ofReal.comp continuous_neg).mul continuous_const
  have mem {s : ℝ} (hs : s∈Icc 0 d) : f s∈S := by
    change 0≤(f s).re ∧ -d≤(f s).im ∧ (f s).im≤0
    simpa [f] using (show 0≤(0:ℝ) ∧ -d≤ -s ∧ -s≤0 from ⟨le_rfl,neg_le_neg hs.2,neg_nonpos.mpr hs.1⟩)
  let G := fun s => rootEnergy (-I)*A (f s)
  have cG : ContinuousOn G (Icc 0 d) := fun s hs => (continuousAt_const.mul ((an (mem hs)).continuousAt.comp cf.continuousAt)).continuousWithinAt
  have left (s : ℝ) (hs : s∈Icc 0 d) : ρ (f s)=(Real.sqrt s:ℂ)*G s := by
    dsimp [ρ,G,f]; rw [rootEnergy_rotated s hs.1]; ring
  obtain ⟨B,hI,hlim,hb⟩ := strip_decay_majorant hX hC cρ (fun z hx hy =>
    (H z hx ((him (z:=z) ⟨(by linarith : 0≤z.re),hy⟩).trans (min_le_right ..))).2)
  have h := fullFourier_strip_endpoint hd0 cρ dρ cG left hI hlim hb
  simpa only [ρ, A, fourierLead, G,f,neg_zero,Complex.ofReal_zero,zero_mul] using h
end ABCFormal.Compact
