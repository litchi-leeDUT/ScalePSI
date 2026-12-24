import Full41
import Uniform41

noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical

variable {N Id I J K S L R : Type} {U : Option N → Type} {V : Option (Option Id) → Type}
  [Field K] [Fintype K] [AddCommGroup L]

/-- The prelude is sampled without either honest application input or
the ideal key. A pre-opening refusal need not produce a dummy registration. -/
structure Prelude (U : Option N → Type) (V : Option (Option Id) → Type)
    (I J K S L R : Type) [Field K] [Fintype K] where
  ds : Option N → Word
  ur : Row V
  vs : Matrix U
  wr : Matrix V
  start : Make U V I J K S L R

abbrev Pre (U : Option N → Type) (V : Option (Option Id) → Type)
    (I J K S L R : Type) [Field K] [Fintype K] :=
  S × (Addr Id J → R) ⊕ Prelude U V I J K S L R

variable [Fintype Id] [Fintype I] [Fintype N] [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

def evalPre (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (d dummy : I → L) (stop : S → Sim.Query (Addr Id J) R ℝ) (ideal : Bool) :
    Pre U V I J K S L R → ℝ
  | .inl h => Sim.evaluate h.2 (stop h.1)
  | .inr p => if ideal then simulated hc e embed p.ds p.ur p.vs p.wr p.start d dummy
              else issued hc e embed p.ds p.ur p.vs p.wr p.start d

/-- Root quantifier includes every prelude outcome, including malformed
rows and refusal, not just the distribution conditioned on issuance. -/
theorem session (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (d dummy : I → L) (stop : S → Sim.Query (Addr Id J) R ℝ)
    {A : Type} {dist : (A → ℝ) → ℝ} (law : Measure A dist 1)
    (boot : A → Pre U V I J K S L R)
    (n : ℕ) (limit : ∀ u p, boot u = .inr p → ∀ r z y c,
      Limit (p.start r z y).tail ((p.start r z y).idealTotal embed c) d n) :
    |dist (fun u => evalPre hc e embed d dummy stop false (boot u)) -
      dist (fun u => evalPre hc e embed d dummy stop true (boot u))| ≤ 2*(prefixPrice K+n/(2:ℝ)^128) := by
  apply le_trans (measureGap law _ _ _ ?_) (one_mul _).le
  intro u
  cases ht : boot u with
  | inl t =>
    simp only [evalPre,sub_self,abs_zero]
    unfold prefixPrice toll fee
    positivity
  | inr t =>
    exact reduction hc e embed t.ds t.ur t.vs t.wr t.start d dummy n (limit u t ht)

/-- A pointwise hybrid that agrees until a named bad event. -/
theorem identicalUntil {A : Type} {μ : (A → ℝ) → ℝ} {m : ℝ} (law : Measure A μ m)
    (r s : A → ℝ) (hr : Safe r) (hs : Safe s) (bad : A → Prop)
    (good : ∀ x, ¬bad x → r x = s x) :
    |μ r-μ s| ≤ μ (fun x => if bad x then 1 else 0) := by
  induction law with
  | atom x =>
    by_cases h : bad x
    · simp only [if_pos h,abs_le]
      constructor <;> linarith only [(hr x).1,(hr x).2,(hs x).1,(hs x).2]
    · simp [good x h,h]
  | scale u hu _ ih =>
    rw [← mul_sub,abs_mul,abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left ih hu
  | add _ _ a b =>
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add a b)
  | mean _ _ _ h =>
    rw [← avg_sub]
    exact (avg_abs_le _).trans (avg_mono h)

end PSI.Reduction41
