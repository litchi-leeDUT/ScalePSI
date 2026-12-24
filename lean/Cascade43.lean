import AuditStep43
noncomputable section
namespace PSI.Reg43
open Issue41 Issue41.AuditRows
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- At each audit the new row pairs can be functions of the entire history.
The only successful continuation arguments are G, D, Dx and the body.
The answer and other publicly determined fields can be captured by n. -/
inductive Chain (O : Type) : ℕ → Type 1 where
  | endAt {n} (o : O) : Chain O n
  | draw {n} {A : Type} [Fintype A] [Nonempty A] (next : A → Chain O n) : Chain O n
  | check {n m} (a : AuditRows m) (stop : Z m → O)
      (next : Z m → DSeed → Key → Body m → Chain O n) : Chain O (n+1)

namespace Chain
variable {O : Type} {n : ℕ}
def run (b : Bool) (f : O → ℝ) : {n : ℕ} → Chain O n → ℝ
 | _, .endAt o => f o
 | _, @Chain.draw _ _ _ _ _ next => avg fun y => run b f (next y)
 | _, .check a stop next => step b a (fun z => f (stop z)) fun z d k t => run b f (next z d k t)

theorem safe (c : Chain O n) (f : O → ℝ) (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    run b f c ∈ Set.Icc (0:ℝ) 1 := by
  induction c with
  | endAt o => exact hf o
  | draw next ih => exact Sim.unit_avg _ ih
  | check a stop next ih => exact bounded _ _ _ _ (fun _ => hf _) ih

theorem cascade (c : Chain O n) (f : O → ℝ) (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1) :
    |run false f c - run true f c| ≤ n*fee := by
  induction c with
  | endAt o => simp only [run,sub_self,abs_zero]; unfold fee; positivity
  | draw next ih => exact Sim.avg_gap _ _ _ ih
  | @check n m a stop next ih =>
    rw [run,run,Nat.cast_succ,add_mul,one_mul,add_comm]
    refine (abs_sub_le _ (step true a (fun z => f (stop z))
      (fun z d k t => run false f (next z d k t))) _).trans (add_le_add ?_ ?_)
    · exact replaceOne _ _ _ (fun _ _ _ _ => safe _ f hf false)
    · exact contract _ _ _ _ (by unfold fee; positivity) ih

/-- Output can include the residual query interface as well as a plan for
the complete rest of the session. Equal scores on earlier stops suffice. -/
theorem transfer (c : Chain O n) (f g : O → ℝ) (hf : ∀ o, f o ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (gap : ∀ o, |f o - g o| ≤ ε) :
    |run false f c - run true g c| ≤ n*fee + ε := by
  refine (abs_sub_le _ (run true f c) _).trans (add_le_add (cascade c f hf) ?_)
  induction c with
  | endAt o => exact gap o
  | draw next ih => exact Sim.avg_gap _ _ _ ih
  | check a stop next ih =>
    rw [run,run]
    apply Sim.avg_gap
    intro z
    apply Sim.avg_gap
    intro d
    apply Sim.avg_gap
    intro x
    split
    · exact Sim.avg_gap _ _ _ fun k => ih z d k _
    · exact gap _

end Chain
end PSI.Reg43
