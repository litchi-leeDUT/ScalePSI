import Adaptive42
noncomputable section
namespace PSI.Window42.Tree
open Cut39
open scoped Classical
variable {I K X O : Type} [Field K] [Fintype K] [Fintype I]

/-- Maximum number of *holder-corrupt* double blocks on any one path. -/
inductive Budget : Tree I K X O → ℕ → Prop
 | last (o) (m) : Budget (.last o) m
 | draw {Y : Type} [Fintype Y] [Nonempty Y] (π : X → (I → K) → Equiv.Perm Y)
     (n : Y → Tree I K X O) (m) (h : ∀ y, Budget (n y) m) :
     Budget (.draw π n) m
 | audit (i : I) (g : Gate K) (a : O) (n : K → K → Tree I K X O)
     (m) (h : ∀ u e, Budget (n u e) m) : Budget (.audit i g a n) (m+g.risk)

omit [Fintype I] in
lemma bounded (t : Tree I K X O) (x : X) (k : I → K) (f : O → ℝ)
    (hf : ∀ o, UnitScore (f o)) : UnitScore (raw x k f t) := by
  induction t with
  | last o => exact hf o
  | draw π n ih => exact Sim.unit_avg _ fun _ => ih _
  | audit i g a n ih => exact g.runOK _ _ _ (hf _) ih

set_option maxHeartbeats 600000 in
theorem smooth (hc : Fintype.card K = 2^128) (x : X) (k : I → K) (f : O → ℝ)
    (hf : ∀ o, UnitScore (f o)) {t : Tree I K X O} {m : ℕ} (budget : Budget t m)
    (p : Weights I K) (hp : valid p) :
    |paths false (scored k f) t p - paths true (scored k f) t p| ≤ m*toll := by
  induction budget generalizing p with
  | last =>
    rw [paths,paths,sub_self,abs_zero]
    unfold toll
    positivity
  | draw π n m _ ih =>
    rw [paths,paths]
    exact Sim.avg_gap _ _ _ fun i => ih i p hp
  | audit i g a n m _ ih =>
    rw [paths,paths,add_sub_add_left_eq_sub,Nat.cast_add,add_mul,add_comm (↑m*toll)]
    let h (s : Bool) (u e : K) := mark p i (g.factor s u e)
    let r (u e : K) := weight p k * raw x k f (n u e)
    have hr (u e : K) : UnitScore (r u e) := by
      have w := weightOK hp k
      have b := bounded (n u e) x k f hf
      exact ⟨mul_nonneg w.1 b.1,mul_le_one₀ w.2 b.1 b.2⟩
    let z (s : Bool) := avg fun u => avg fun e => paths false (scored k f) (n u e) (h s u e)
    have re (s : Bool) : z s =
        avg (fun u => avg (fun e => g.factor s u e (k i) * r u e)) := by
      apply avg_ext
      intro u
      apply avg_ext
      intro e
      unfold h r
      rw [factorize _ x,applyMark]
      ring
    have first : |z false-z true| ≤ g.risk*toll := by
      rw [re,re]
      exact g.smoothGap hc (k i) r hr
    refine (abs_sub_le _ (z true) _).trans (add_le_add first ?_)
    apply Sim.avg_gap
    intro u
    apply Sim.avg_gap
    intro e
    exact ih u e (h true u e) (markValid hp _ _ (g.factorOK _ _ _))

variable [Fintype X] [Nonempty X]
theorem jointSmooth (hc : Fintype.card K = 2^128)
    {t : Tree I K X O} {m : ℕ} (budget : Budget t m)
    (f : (I → K) → X → O → ℝ) (hf : ∀ k x o, UnitScore (f k x o)) :
    |avg (fun k => avg (fun x => raw x k (f k x) t)) -
    paths true (fun p o => avg (fun k => avg (fun x => weight p k * f k x o))) t unitW|
       ≤ m*toll := by
  have h (s : Bool) :
      avg (fun k => avg (fun x => paths s (scored k (f k x)) t unitW)) =
      paths s (fun p o => avg (fun k => avg (fun x => weight p k * f k x o))) t unitW := by
    simp_rw [commute]
    rfl
  rw [joint,← h false,← h true]
  apply Sim.avg_gap
  intro k
  apply Sim.avg_gap
  intro x
  exact smooth hc x k (f k x) (hf k x) budget unitW unitValid

end PSI.Window42.Tree
