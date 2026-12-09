import ABCFormal.StripFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integrable horizontal-strip envelopes for a density with a three-halves
power bound at high energy. -/
noncomputable section
namespace ABCFormal
open Set Filter MeasureTheory Complex
open scoped Topology
theorem strip_decay_majorant {ρ : ℂ→ℂ} {d R C : ℝ}
    (hR : 1≤R) (_hC : 0≤C) (hc : ContinuousOn ρ (Ici 0 ×ℂ Icc (-d) 0))
    (hh : ∀ z : ℂ, R≤z.re → z.im∈Icc (-d) 0 → ‖ρ z‖*(Real.sqrt z.re)^3≤C) :
    ∃ B : ℝ→ℝ, IntegrableOn B (Ioi 0) ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ x : ℝ, 0≤x → ∀ y∈Icc (-d) 0, ‖ρ ((x:ℂ)+(y:ℂ)*I)‖≤B x := by
  let S := Icc 0 R ×ℂ Icc (-d) 0
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (hc.mono (fun _ h => ⟨h.1.1,h.2⟩))
  let B := fun (x : ℝ) => if x≤R then M else C*x^(-(3/2:ℝ))
  have hR' := zero_lt_one.trans_le hR
  have hi : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR'.le,integrableOn_union]
    constructor
    · exact ((intervalIntegrable_const (μ:=volume) (a:=(0:ℝ)) (b:=R) (c:=M)).1).congr_fun
        (fun x hx => by simp [B,hx.2]) measurableSet_Ioc
    · apply ((integrableOn_Ioi_rpow_of_lt (a:= -(3/2:ℝ)) (by norm_num) hR').const_mul C).congr
      exact (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono fun x hx => by simp [B,not_le.mpr (show R<x from hx)]
  refine ⟨B,hi,?_,?_⟩
  · apply (show Tendsto (fun x : ℝ => C*x^(-(3/2:ℝ))) atTop (𝓝 0) by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).const_mul C).congr'
    exact (eventually_gt_atTop R).mono fun x hx => by simp [B,not_le.mpr hx]
  · intro x hx y hy
    let z := (x:ℂ)+(y:ℂ)*I
    have hre : z.re=x := by simp [z]
    have him : z.im=y := by simp [z]
    by_cases h : x≤R
    · simpa [B,h] using hM z (show z∈S by
        change z.re∈Icc 0 R ∧ z.im∈Icc (-d) 0
        rw [hre,him]; exact ⟨⟨hx,h⟩,hy⟩)
    have hx0 := hR'.trans (lt_of_not_ge h)
    have he : (Real.sqrt x)^3=x^(3/2:ℝ) := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hx]
      congr 1; norm_num
    have hbound := hh z (hre ▸ (lt_of_not_ge h).le) (him ▸ hy)
    rw [hre,he] at hbound
    change ‖ρ z‖≤B x
    rw [show B x=C*x^(-(3/2:ℝ)) by simp [B,h],Real.rpow_neg hx,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr hbound
end ABCFormal
