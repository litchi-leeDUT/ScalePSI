import Pages40

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical
variable {Id P R : Type}

def branchWord (e delta : Word) (b : Bool) := if b then e+delta else e

theorem offBranch (e delta : Word) (b : Bool) :
    branchWord e delta (!b) = branchWord e delta b + delta := by
  cases b
  · rfl
  · funext i
    simp [branchWord, add_assoc,CharTwo.add_self_eq_zero]

theorem treeWord (missing known total : Word) (law : missing + known = total) :
    missing = known + total := by
  rw [← law]
  funext i
  simp [add_left_comm (known i),CharTwo.add_self_eq_zero]

/-- The known contribution can be the sum of every other node of a level. -/
theorem levelWord {J : Type} [Fintype J] [DecidableEq J] (d : Word)
    (node : J → Word) (j : J) (law : ∑ i, node i = d) :
    node j = (∑ i ∈ Finset.univ.erase j, node i) + d := by
  apply treeWord
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ _),law]

variable [Fintype Id]
abbrev Obs (Id P R : Type) := Sim.Query (Addr Id P) R ℝ

/-- The right-oriented hidden word vector comes from actual raw deltas and
the visible f. Even the opposite orientation's whole secret may be fixed
in the continuation. Here V is the reconstructed public tape, not a secret. -/
theorem registeredGap {S : Type} [Fintype S] {I : S → Type} {J : Id → Type}
    [∀ i, Fintype (I i)] [∀ j, Fintype (J j)]
    (d : S → Word) (u : Row J) (v : Matrix I) (w : Matrix J)
    (run : Tape I J → Tape I J → Row I → Obs Id P R)
    (tab : Tape I J → Tape I J → Row I → Addr Id P → R)
    (ref : Tape I J → Tape I J → Row I → Reference Id P)
    (a : Tape I J → Tape I J → Row I → (Id → Word) → Addr Id P → R)
    (wt : Tape I J → Tape I J → Row I → (Id → Word) → ℝ)
    (hw : ∀ r z y, Safe (wt r z y))
    (hs : ∀ r z y t, UnitScore (Sim.evaluate t (run r z y)))
    (n : ℕ) (limit : ∀ r z y, (Sim.logOf (tab r z y) (run r z y)).length ≤ n) :
    let e := both d u v w
    let score := fun r z (y : Hidden I J) =>
      wt r z y.1 y.2 * (Sim.evaluate (patch (ref r z y.1) (tab r z y.1) (a r z y.1) y.2)
        (run r z y.1) - Sim.evaluate (tab r z y.1) (run r z y.1))
    |avg (fun r => avg (fun x => score r (e r) (x+r.1)))| ≤ n / (2:ℝ)^128 := by
  intro e score
  rw [show avg (fun r => avg (fun x => score r (e r) (x+r.1))) =
      avg (fun z => avg (fun y => score (e.symm z) z y)) from actualRegistration d u v w score]
  refine (avg_abs_le _).trans ?_
  apply le_trans _ (avg_const (A := Tape I J) ((n:ℝ)/2^128)).le
  apply avg_mono
  intro z
  let r := e.symm z
  rw [avg_prod (fun y x => score r z (y,x))]
  refine (avg_abs_le _).trans ?_
  apply le_trans _ (avg_const (A := Row I) ((n:ℝ)/2^128)).le
  apply avg_mono
  intro y
  exact pageGap (run r z y) (tab r z y) (ref r z y) (a r z y)
    (hs r z y) (wt r z y) (hw r z y) n (limit r z y)

variable {D K I L S : Type} [Field K] [Fintype K] [AddCommGroup L]

/-- The v39 conclusion for a shared typed program. There is no locality
hypothesis and the denominator is the word space, not the vector space. -/
theorem typedJoint (hc : Fintype.card K = 2^128) (b : Backend D K I L S (Addr Id P) R)
    (side : Shift K S (Addr Id P) R ⊕ Project K S (Addr Id P) R) (s : S) (d : D)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Obs Id P R)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x)))
    (a : K → Result S (Snap S I L K) (Addr Id P) R → (Id → Word) → Addr Id P → R)
    (ref : K → Result S (Snap S I L K) (Addr Id P) R → Reference Id P)
    (n : ℕ) (limit : ∀ w (v : Result S (Snap S I L K) (Addr Id P) R),
      (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    let changed := fun w v => avg (fun x => Sim.evaluate (patch (ref w v) v.2 (a w v) x)
        (run (disclose w v.1)))
    |scoreReal (full hc b side s) d changed - scoreCore (full hc b side s) (post run)| ≤
       prefixPrice K + n / (2:ℝ)^128 := by
  intro changed
  let G := full hc b side s
  have delta := completeDerivation hc b side s
  have hp (w : K) : Safe (changed w) := fun v => Sim.unit_avg _ (fun x => h _ _)
  have first := cut G (derive delta) d changed hp
  have close (w : K) (v : Result S (Snap S I L K) (Addr Id P) R) :
      |changed w v - post run w v| ≤ n / (2:ℝ)^128 := by
    have z := pageGap (run (disclose w v.1)) v.2 (ref w v) (a w v) (h _)
      (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) n (limit w v)
    simp only [one_mul,avg_sub,avg_const] at z
    exact z
  have last : |scoreCore G changed - scoreCore G (post run)| ≤ n / (2:ℝ)^128 := by
    apply Sim.avg_gap
    intro w
    simpa only [one_mul] using
      measureGap (probability delta) (changed w) (post run w) _ (close w)
  exact (abs_sub_le _ (scoreCore G changed) _).trans (add_le_add first last)

end PSI.Refine40
