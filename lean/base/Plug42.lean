import Consume42
noncomputable section
namespace PSI.Window42.Tree
open Cut39
open scoped Classical
variable {I K X O V Y R : Type} [Field K] [Fintype K] [Fintype I]
  [Fintype V] [AddCommGroup V] [Module K V] [Fintype Y] [DecidableEq Y]

def useBody (real : Bool) (j : I) (k : I → K) (F d : V → Y) (r : V → V → ℝ) (b : V) :=
  avg fun u => one (F b) (d u) * (if real then r u (b - k j • u) else avg (r u))

omit [Fintype Y] in
theorem withBody (j : I) (p : Weights I K) (F d : V → Y) (r : V → V → ℝ) (real : Bool) :
    avg (fun k => avg (fun b => weight p k * useBody real j k F d r b)) =
      exposure real j p F d r := by
  unfold useBody exposure
  simp_rw [← mul_avg]
  rw [show (fun k => avg (fun b => avg fun u => weight p k *
          (one (F b) (d u) * (if real then r u (b - k j • u) else avg (r u))))) =
      (fun k => avg (fun u => avg fun b => weight p k *
          (one (F b) (d u) * (if real then r u (b - k j • u) else avg (r u))))) from
          funext fun _ => avg_swap _, avg_swap]
  apply avg_ext
  intro u
  cases real with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    simp only [mul_avg,avg_mul,prob,mul_assoc]
  | true =>
    simp only [↓reduceIte]
    have shift (k : I → K) :
        avg (fun b => weight p k * (one (F b) (d u) * r u (b - k j • u))) =
        avg (fun x => weight p k * (one (F (x + k j • u)) (d u) * r u x)) := by
      simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
        (avg_equiv (Equiv.addRight (k j • u)) (fun b =>
          weight p k * (one (F b) (d u) * r u (b - k j • u)))).symm
    simp_rw [shift]
    rw [avg_swap]
    simp only [← mul_assoc,avg_mul]

variable [Fintype X] [Nonempty X] [Fintype R] [Nonempty R]
/-- The body accessed at this cut may be chosen by the whole visible history.
It is taken from the original bank of the raw experiment. -/
theorem plug (hc : Fintype.card K = 2^128) (t : Tree I K X O)
    (read : O → X ≃ V × R) (key : O → I) (F d : O → V → Y) (r : O → V → V → ℝ)
    (hr : ∀ o u x, UnitScore (r o u x)) :
    let eval := fun flag => avg fun k => avg fun x => raw x k (fun z : Option O =>
      z.elim 0 (fun o => useBody flag (key o) k (F o) (d o) (r o) (read o x).1)) t.consumers
    |eval true - eval false| ≤ toll := by
  have h (a : Bool) (p : Weights I K) (z : Option O) :
      avg (fun k => avg (fun x => weight p k * z.elim 0 (fun o =>
        useBody a (key o) k (F o) (d o) (r o) (read o x).1))) =
      z.elim 0 (fun o => exposure a (key o) p (F o) (d o) (r o)) := by
    cases z with
    | none =>
      simp
    | some o =>
      simp only [Option.elim_some]
      rw [← withBody]
      apply avg_ext
      intro k
      rw [avg_equiv (read o) (fun y => weight p k *
        useBody a (key o) k (F o) (d o) (r o) y.1)]
      rw [avg_prod (fun b (_ : R) => weight p k *
        useBody a (key o) k (F o) (d o) (r o) b)]
      simp
  dsimp only
  rw [joint,joint]
  simp_rw [h]
  exact consume hc t false key F d r hr

end PSI.Window42.Tree
