import Distribution39
/- Adaptive first-hit bound. One address can nominate at most one point of
one secret; no restriction is placed on the number of private pages. -/
noncomputable section
namespace PSI.Cut39
open Finset
open scoped Classical
variable {X Q R S P D I L K : Type} [Fintype X] [Nonempty X]
  [Field K] [Fintype K] [AddCommGroup L]

lemma marked (qs : List Q) (guess : Q → X) :
    avg (fun x => if x ∈ (qs.map guess) then (1:ℝ) else 0) ≤
      qs.length / (Fintype.card X : ℝ) := by
  have h : (univ.filter (fun x => x ∈ qs.map guess)) ⊆ (qs.map guess).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (mem_filter.mp hx).2
  have n := (card_le_card h).trans (List.toFinset_card_le _)
  rw [List.length_map] at n
  unfold avg
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr n) (by positivity)

theorem hiddenPost (p : Sim.Query Q R ℝ) (t : Q → R) (changed : X → Q → R)
    (safe : ∀ h, UnitScore (Sim.evaluate h p)) (guess : Q → X)
    (fresh : ∀ x q, guess q ≠ x → changed x q = t q)
    (wt : X → ℝ) (hw : Safe wt) (n : ℕ) (bound : (Sim.logOf t p).length ≤ n) :
    |avg (fun x => wt x * (Sim.evaluate (changed x) p - Sim.evaluate t p))| ≤
      n / (Fintype.card X : ℝ) := by
  let qs := Sim.logOf t p
  refine (avg_abs_le _).trans (le_trans ?_ ((marked qs guess).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))))
  apply avg_mono
  intro x
  split
  · rw [abs_mul,abs_of_nonneg (hw x).1]
    refine mul_le_one₀ (hw x).2 (abs_nonneg _) ?_
    have u := safe (changed x)
    have v := safe t
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2,v.1,v.2]
  · next h =>
    have ht : ∀ q ∈ Sim.logOf t p, changed x q = t q :=
      fun q hq => fresh x q (fun e => h (List.mem_map.mpr ⟨q,hq,e⟩))
    simp [(Sim.replay t (changed x) p ht).1]

/-- Changing a private suffix table only at nominated addresses. The
assumptions are local per query, not equality of two complete oracles. -/
theorem queryJoint (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S) (d : D)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x)))
    (change : K → Result S (Snap S I L K) Q R → X → Q → R)
    (guess : K → Result S (Snap S I L K) Q R → Q → X)
    (locality : ∀ w v x q, guess w v q ≠ x → change w v x q = v.2 q)
    (n : ℕ) (limit : ∀ w (v : Result S (Snap S I L K) Q R), (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    let patched := fun w v => avg (fun x => Sim.evaluate (change w v x) (run (disclose w v.1)))
    |scoreReal (full hc b side s) d patched - scoreCore (full hc b side s) (post run)| ≤
       prefixPrice K + n / (Fintype.card X : ℝ) := by
  intro patched
  let G := full hc b side s
  have delta := completeDerivation hc b side s
  have hp (w : K) : Safe (patched w) := fun v => Sim.unit_avg _ (fun x => h _ _)
  have first := cut G (derive delta) d patched hp
  have close (w : K) (v : Result S (Snap S I L K) Q R) :
      |patched w v - post run w v| ≤ n / (Fintype.card X : ℝ) := by
    have z := hiddenPost (run (disclose w v.1)) v.2 (change w v) (h _)
      (guess w v) (locality w v) (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) n (limit w v)
    simp only [one_mul,avg_sub,avg_const] at z
    exact z
  have last : |scoreCore G patched - scoreCore G (post run)| ≤ n / (Fintype.card X : ℝ) := by
    apply Sim.avg_gap
    intro w
    simpa only [one_mul] using
      measureGap (probability delta) (patched w) (post run w) _ (close w)
  exact (abs_sub_le _ (scoreCore G patched) _).trans (add_le_add first last)

end PSI.Cut39
