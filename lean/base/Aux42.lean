import Plug42
noncomputable section
namespace PSI.Window42
open scoped Classical
variable {K : Type} [Field K]

theorem residualA (s t v n0 u n1 β r' e x b : K) :
    s + (t + v*n0 + u*((n1+β*r')+β*e)) + x*(b+u*β) =
    (t+v*n0+x*b+s+u*n1) + (u*(x+(e+r')))*β := by ring

theorem residualB (s t v n0 u K1 β e a y α r d : K) :
    (s + v*((n0+α*r)+α*d) + u*(K1+β*(e+a+v*α))) + t + (a+v*α)*y =
    (s+t+v*n0+u*(K1+β*e)+a*(u*β+y)) + (v*((d+r)+u*β+y))*α := by ring

namespace Tree
variable {I X O : Type} [Fintype I] [Fintype K]

/-- The index, coefficient and constant can all depend on the current visible
direction. A zero coefficient is charged separately and is never divided by. -/
def affineMass (i : O → I) (A D : O → K) (p : Weights I K) : Option O → ℝ
 | none => 0
 | some o => avg fun k => weight p k *
     (if D o ≠ 0 ∧ A o + D o * k (i o) = 0 then (1:ℝ) else 0)

theorem affineGuess (t : Tree I K X O) (s : Bool) (i : O → I) (A D : O → K) :
    |paths s (affineMass i A D) t.consumers unitW -
      paths s (fun _ _ => 0) t.consumers unitW| ≤ 1/(Fintype.card K : ℝ) := by
  refine passGap t s (affineMass i A D) (fun _ _ => 0) _ (fun _ => rfl) ?_ unitValid
  intro p hp o
  rw [sub_zero,abs_of_nonneg]
  · apply le_trans _ (firstGuess hp (i o) (-A o / D o))
    apply avg_mono
    intro k
    apply mul_le_mul_of_nonneg_left _ (weightOK hp k).1
    split
    · rename_i good
      have eq : k (i o) = -A o / D o := by
        rw [eq_div_iff good.1, mul_comm]
        exact eq_neg_of_add_eq_zero_right good.2
      simp [eq]
    · split <;> norm_num
  · apply avg_nonneg
    intro k
    exact mul_nonneg (weightOK hp k).1 (by split <;> norm_num)
end Tree
end PSI.Window42
