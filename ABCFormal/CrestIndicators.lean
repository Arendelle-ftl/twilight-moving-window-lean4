import ABCFormal.CrestLeftTail

noncomputable section
namespace ABCFormal.PoschlSeries
def crestOutside (ε q : ℝ) (n : ℕ) : Prop := (n:ℝ)≤(1-ε)*q ∨ (1+ε)*q≤(n:ℝ)
instance (ε q : ℝ) (n : ℕ) : Decidable (crestOutside ε q n) := by unfold crestOutside; infer_instance

end ABCFormal.PoschlSeries
