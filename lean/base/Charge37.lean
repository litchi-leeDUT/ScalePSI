import Mathlib

/- Prefix probability and row collision bounds, independent of any protocol axiom. -/
namespace Issue37
open Finset

theorem triangle_weight (r : ℕ) : (r+1)*(r+2) ≤ 3*2^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    by_cases hr : r = 0
    · subst r; norm_num
    rw [pow_succ]
    have : 1 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_right (r+2) this]

/-- L counts all rows, f the free rows and d the minimum number of
    disagreeing neighbours of a row. A heterogeneous free set has at
    least two members, each with at least one disagreeing neighbour. -/
theorem charge (r f d h : ℕ) (hf : 2 ≤ f) (hh : 1 ≤ h) (hd : d ≤ r+h) :
    2*(f+r)*d ≤ 3*2^r*(f*h) := by
  have a : 2*(f+r) ≤ (r+2)*f := by nlinarith [Nat.mul_le_mul_left r hf]
  have b : d ≤ (r+1)*h := by nlinarith [Nat.mul_le_mul_left r hh]
  calc
    _ ≤ ((r+2)*f)*((r+1)*h) := Nat.mul_le_mul a b
    _ = ((r+1)*(r+2))*(f*h) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (triangle_weight r)

/-- In cardinalities, fractions of choices and bad projections combine
    before conditioning on acceptance. f may even be smaller than k. -/
theorem rank_mass (k s r f : ℕ) (h : f+r = k+s) :
    2^s * min (2^f) (2^k) ≤ (2:ℕ)^(f+r) := by
  rw [h, pow_add, mul_comm]
  exact Nat.mul_le_mul_right _ (min_le_right _ _)

variable {I B : Type} [Fintype I] [DecidableEq B]
def dist (e : I → B) (T : Finset I) (i : I) : ℕ :=
  (T.filter fun j => e i ≠ e j).card

theorem global (e : I → B) (p : I) :
    (∑ i, dist e univ i) ≤ 2*Fintype.card I*dist e univ p := by
  have row (i : I) : dist e univ i ≤ dist e univ p +
      (if e p ≠ e i then Fintype.card I else 0) := by
    by_cases h : e p ≠ e i
    · rw [if_pos h]
      exact le_trans (card_le_univ _) (Nat.le_add_left _ _)
    · rw [if_neg h,add_zero]
      simp [dist, not_ne_iff.mp h]
  calc
    _ ≤ ∑ i, (dist e univ p + (if e p ≠ e i then Fintype.card I else 0)) :=
      sum_le_sum fun i _ => row i
    _ = _ := by
      rw [sum_add_distrib, ←sum_filter]
      simp [dist]
      ring

theorem charge_free (e : I → B) (p : I) (F : Finset I)
    (lowest : ∀ i, dist e univ p ≤ dist e univ i)
    (hf : 2 ≤ F.card) (het : ∀ i ∈ F, 1 ≤ dist e F i) :
    (∑ i, dist e univ i) ≤ 3*2^(Fintype.card I-F.card)*(∑ i ∈ F, dist e F i) := by
  classical
  let r := Fintype.card I - F.card
  have split : F.card+r = Fintype.card I := Nat.add_sub_of_le (card_le_univ _)
  have row (i : I) : dist e univ p ≤ r+dist e F i := by
    have sub : (univ.filter (fun j => e i ≠ e j)) ⊆
        (univ \ F) ∪ (F.filter fun j => e i ≠ e j) := by
      intro j hj
      by_cases hjf : j ∈ F
      · exact mem_union_right _ (mem_filter.mpr ⟨hjf,(mem_filter.mp hj).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hjf⟩)
    have u := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff (subset_univ _), card_univ] at u
    exact (lowest i).trans u
  have aux (i : I) (hi : i ∈ F) : (∑ j, dist e univ j) ≤
      3*2^r*(F.card*dist e F i) := by
    have h := charge r F.card (dist e univ p) _ hf (het i hi) (row i)
    rw [split] at h
    exact (global e p).trans h
  have agg := sum_le_sum aux
  rw [sum_const, smul_eq_mul, ←mul_sum, ←mul_sum] at agg
  rw [mul_left_comm] at agg
  exact Nat.le_of_mul_le_mul_left agg (by omega)

/-- A separate accounting step, with weights that include the probability
    of accepting the constrained choices. No conditional resampling. -/
theorem aggregate {A : Type} [Fintype A] (mass collisions : A → ℚ)
    (total eps : ℚ) (pos : 0 < total)
    (h : ∀ a, total * mass a ≤ 3 * collisions a)
    (cap : ∑ a, collisions a ≤ eps * total) :
    ∑ a, mass a ≤ 3 * eps := by
  apply le_of_mul_le_mul_left _ pos
  have g := sum_le_sum (s := (univ : Finset A)) fun i _ => h i
  rw [←mul_sum, ←mul_sum] at g
  nlinarith

end Issue37
#print axioms Issue37.aggregate
#print axioms Issue37.triangle_weight
#print axioms Issue37.rank_mass
#print axioms Issue37.charge_free
