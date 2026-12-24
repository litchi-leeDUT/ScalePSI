import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Terminal lemmas. A score includes everything the distinguisher does after the cut.
These algebraic lemmas do not assume a posterior distribution on accepting executions. -/
namespace ScalePSI38
variable {X : Type*} [AddCommGroup X]

def shift (raw : X) : X ≃ X where
  toFun u := u - raw
  invFun r := r + raw
  left_inv x := sub_add_cancel x raw
  right_inv x := add_sub_cancel_right x raw

theorem translated [Fintype X] (raw : X) (score : X → X → ℝ) :
    (∑ u : X, score (u - raw) u) = ∑ r : X, score r (r + raw) := by
  exact Fintype.sum_equiv (shift raw) _ _ (fun u => by
    change score (u - raw) u = score (u - raw) (u - raw + raw)
    rw [sub_add_cancel])

theorem complement (T H C : X) (correct : H + C = T) : T - H = C := by
  rw [← correct]
  abel

theorem deliver (T H C U : X) (correct : H + C = T) :
    C + (U - C) = U ∧ H - (U - C) = T - U := by
  rw [← correct]
  constructor <;> abel

-- Dummy totals may be arbitrarily different from the real ones.
theorem transfer (Tr Hr Td Hd C U : X)
    (r : Hr + C = Tr) (d : Hd + C = Td) :
    Hr - (U - (Td - Hd)) = Tr - U ∧ C + (U - (Td - Hd)) = U := by
  rw [complement _ _ _ d]
  exact ⟨(deliver _ _ _ _ r).2, (deliver _ _ _ _ r).1⟩

-- The observer may refuse on the basis of the complete translated seed.
theorem withAbort [Fintype X] (Tr Hr Td Hd C : X)
    (r : Hr + C = Tr) (d : Hd + C = Td)
    (release : X → Bool) (score : X → Option X → ℝ) :
    (∑ u : X, score (u - (Td - Hd))
        (if release (u - (Td - Hd)) then some (Tr - u) else none)) =
    ∑ m : X, score m (if release m then some (Hr - m) else none) := by
  rw [complement _ _ _ d, ← complement _ _ _ r]
  refine Fintype.sum_equiv (shift (Tr - Hr)) _ _ (fun u => ?_)
  change score (u - (Tr - Hr)) _ =
    score (u - (Tr - Hr)) (if release (u - (Tr - Hr)) then some (Hr - (u - (Tr - Hr))) else none)
  rw [show Hr - (u - (Tr - Hr)) = Tr - u by abel]

-- Affine extraction for counterfactual byte evaluations, including zero slopes.
theorem slope {F : Type*} [Field F] (a b c d : F) (h : c ≠ d) :
    ((b + c*a) - (b + d*a))/(c-d) = a := by
  rw [add_sub_add_left_eq_sub, ← sub_mul]
  exact mul_div_cancel_left₀ a (sub_ne_zero.mpr h)

-- Real registration, actual and dummy pre-refresh comparisons, final RO change.
theorem sandwich (real issued core dummy ideal reg cut close : ℝ)
    (regH : |real - issued| ≤ reg)
    (realH : |issued - core| ≤ cut)
    (dummyH : |dummy - core| ≤ cut)
    (progH : |dummy - ideal| ≤ close) :
    |real - ideal| ≤ reg + 2 * cut + close := by
  rw [abs_le] at *
  constructor <;> linarith

-- A stopped prefix has no key field. On live prefixes only, discarding
-- the dummy key and attaching an independent true key preserves the core.
inductive Cut (S P K : Type*) where
  | stopped (history : S)
  | live (history : P) (key : K)

section
variable {S P K : Type*} [Fintype K]
def rekey (p : Cut S P K) (key : K) : Cut S P K :=
  match p with
  | .stopped s => .stopped s
  | .live x _ => .live x key

omit [Fintype K] in
theorem keepStop (s : S) (w : K) :
    rekey (Cut.stopped (P := P) s : Cut S P K) w = .stopped s := rfl

theorem independentKey (p : Cut S P K) (f : Cut S P K → ℝ) :
    (∑ w : K, ∑ v : K, f (rekey (rekey p w) v)) =
    ∑ w : K, ∑ _v : K, f (rekey p w) := by
  rw [Finset.sum_comm]
  cases p <;> rfl

-- Sum over two independent tapes and swap the real-key index with the
-- dummy-key index. The score includes a chosen continuation, also on stop.
theorem independentCore {I : Type*} [Fintype I]
    (weight : I → ℝ) (p : I → Cut S P K) (f : Cut S P K → ℝ) :
    (∑ i : I, weight i * ∑ w : K, ∑ v : K, f (rekey (rekey (p i) w) v)) =
    ∑ i : I, weight i * ∑ w : K, ∑ _v : K, f (rekey (p i) w) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [independentKey]
end

end ScalePSI38
