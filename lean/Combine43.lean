import Session41
import Cascade43
import Table43
import Wire43
import Join41
import Freeze41
import Fresh41
import Aux42

noncomputable section
namespace PSI.End43
open Cut39 Refine40 Reduction41
open scoped Classical

/-- Scores are clipped only at the outer observer boundary. This extension is
the identity on an actual probability, including a stopping observation. -/
def score (x : ℝ) := max 0 (min 1 x)
theorem scoreSame {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : score x = x := by
  rw [score,min_eq_right h.2,max_eq_right h.1]

theorem nonexpansive (x y : ℝ) : |score x - score y| ≤ |x-y| := by
  unfold score
  simp only [min_def,max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

variable {N Id I J K S L R : Type} {U : Option N → Type} {V : Option (Option Id) → Type}
  [Field K] [Fintype K] [AddCommGroup L] [Fintype Id] [Fintype I] [Fintype N]
  [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

set_option maxHeartbeats 1400000 in
/-- Core hybrid from the original compressed row choices, through the
joint post-translation tape, to the ideal single-submission continuation.
The group/RO bridge and interpretation of local programs are separate. -/
theorem core (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (d dummy : I → L) (stop : S → Sim.Query (Addr Id J) R ℝ)
    {m : ℕ} {O : Type} (tree : Reg43.Chain O m) (boot : O → Pre U V I J K S L R)
    (n : ℕ) (limit : ∀ o p, boot o = .inr p → ∀ r z y c,
      Limit (p.start r z y).tail ((p.start r z y).idealTotal embed c) d n) :
    |tree.run false (fun o => score (evalPre hc e embed d dummy stop false (boot o))) -
     tree.run true (fun o => score (evalPre hc e embed d dummy stop true (boot o)))| ≤
       m*Reg43.fee + 2*(prefixPrice K+n/(2:ℝ)^128) := by
  apply Reg43.Chain.transfer
  · intro o
    exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  intro o
  apply (nonexpansive _ _).trans
  cases hb : boot o with
  | inl t =>
    simp only [evalPre,sub_self,abs_zero]
    unfold prefixPrice toll fee
    positivity
  | inr p =>
    exact reduction hc e embed p.ds p.ur p.vs p.wr p.start d dummy n (limit o p hb)

/-- Rejected preprocessing traces have exactly the same contribution, with
no need to predict a later failure before exposing an earlier commitment. -/
theorem commonStops {A B : Type} [Fintype A] (finish : A → Option B) (abort : A → ℝ)
    (f g : A → B → ℝ) :
    avg (fun x => (finish x).elim (abort x) (f x)) -
    avg (fun x => (finish x).elim (abort x) (g x)) =
    avg (fun x => (finish x).elim 0 (fun b => f x b - g x b)) := by
  rw [← avg_sub]
  apply avg_ext
  intro x
  cases finish x <;> simp

end PSI.End43
