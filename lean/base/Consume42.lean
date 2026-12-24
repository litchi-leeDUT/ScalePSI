import Release42
noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical
variable {I K X O : Type} [Field K] [Fintype K] [Fintype I]

namespace Tree

/-- Mark failure of the current audit as no entry to the consumer.
All other explicit refusals can be handled by a zero score at that leaf. -/
def consumers : Tree I K X O → Tree I K X (Option O)
 | .last o => .last (some o)
 | @Tree.draw _ _ _ _ _ _ _ π n => .draw π fun y => consumers (n y)
 | .audit i g _ n => .audit i g none fun u e => consumers (n u e)

omit [Fintype I] in
/-- Propagating a local bound costs one copy on the original mass;
there is no union bound over all possible public prefixes. -/
theorem passGap (t : Tree I K X O) (s : Bool) (f g : Weights I K → Option O → ℝ)
    (ε : ℝ) (stop : ∀ p, f p none = g p none)
    (localBound : ∀ p, valid p → ∀ o, |f p (some o) - g p (some o)| ≤ ε)
    {p : Weights I K} (hp : valid p) :
    |paths s f t.consumers p - paths s g t.consumers p| ≤ ε := by
  induction t generalizing p with
  | last o => exact localBound p hp o
  | draw π n ih =>
    rw [consumers,paths,paths]
    exact Sim.avg_gap _ _ _ fun y => ih y hp
  | audit i q a n ih =>
    rw [consumers,paths,paths,stop,add_sub_add_left_eq_sub]
    exact Sim.avg_gap _ _ _ fun u => Sim.avg_gap _ _ _ fun e =>
      ih u e (markValid hp _ _ (q.factorOK s u e))

def cand (j : I) (c : O → K) (p : Weights I K) : Option O → ℝ
 | none => 0
 | some o => avg fun k => weight p k * if k j = c o then 1 else 0

/-- One named candidate, selected *after* an adaptive prefix and any
number of prior filters on the same key. No division by survival. -/
theorem candidate (t : Tree I K X O) (s : Bool) (j : I) (c : O → K) :
    |paths s (cand j c) t.consumers unitW - paths s (fun _ _ => 0) t.consumers unitW| ≤
    1/(Fintype.card K : ℝ) := by
  refine passGap t s (cand j c) (fun _ _ => 0) _ (fun _ => rfl) ?_ unitValid
  intro p hp o
  rw [sub_zero,abs_of_nonneg]
  · exact firstGuess hp j (c o)
  · apply avg_nonneg
    intro k
    exact mul_nonneg (weightOK hp k).1 (by split <;> norm_num)

variable {V Y : Type} [Fintype V] [AddCommGroup V] [Module K V]
    [Fintype Y] [DecidableEq Y]

/-- A downstream consumer uses a single selected identity. The other
identity factors are integrated, not reset. No fresh-key assumption. -/
def tail (j : I) (p : Weights I K) := ∏ i ∈ Finset.univ.erase j, avg (p i)

theorem tailOK {p : Weights I K} (hp : valid p) (j : I) : UnitScore (tail j p) := by
  have ok (i : I) := Sim.unit_avg _ (hp i)
  exact ⟨Finset.prod_nonneg fun i _ => (ok i).1,
    Finset.prod_le_one (fun i _ => (ok i).1) (fun i _ => (ok i).2)⟩

def exposure (useReal : Bool) (j : I) (p : Weights I K)
    (F d : V → Y) (r : V → V → ℝ) :=
  avg fun u => avg fun x =>
    (if useReal then
       avg (fun k => weight p k * one (F (x + k j • u)) (d u))
     else avg (weight p) * prob F (d u)) * r u x

theorem isolate (hc : Fintype.card K = 2^128) (j : I) (p : Weights I K) (hp : valid p)
    (F d : V → Y) (r : V → V → ℝ) (hr : ∀ u x, UnitScore (r u x)) :
    |exposure true j p F d r - exposure false j p F d r| ≤ toll := by
  have h (u x : V) :
      avg (fun k => weight p k * one (F (x+k j • u)) (d u)) =
      tail j p * filterMass (p j) F d u x :=
    marginal p j (fun k => one (F (x+k • u)) (d u))
  have m : avg (weight p) = tail j p * avg (p j) := by
    rw [split]
    exact (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
  have u := tailOK hp j
  simp only [exposure,Bool.false_eq_true,↓reduceIte,h,m,mul_assoc,mul_avg]
  rw [← mul_sub,abs_mul,abs_of_nonneg u.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) u.2).trans ?_
  simpa only [mul_assoc,mul_avg] using shift128 hc (p j) (hp j) F d r hr

set_option maxHeartbeats 500000 in
/-- The comparison holds uniformly over all transcript-selected functions,
targets, and choices of an identity. -/
theorem consume (hc : Fintype.card K = 2^128) (t : Tree I K X O) (s : Bool)
    (key : O → I) (F d : O → V → Y) (r : O → V → V → ℝ)
    (hr : ∀ o u x, UnitScore (r o u x)) :
    let test := fun flag p (z : Option O) => z.elim 0
      (fun o => exposure flag (key o) p (F o) (d o) (r o))
    |paths s (test true) t.consumers unitW - paths s (test false) t.consumers unitW| ≤ toll := by
  intro test
  refine passGap t s (test true) (test false) toll (fun _ => rfl) ?_ unitValid
  intro p hp o
  exact isolate hc (key o) p hp (F o) (d o) (r o) (hr o)

end Tree
end PSI.Window42
