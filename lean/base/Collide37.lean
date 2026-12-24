import Toe37
import Charge37

/- A finite experiment for the second audit loss. Responses may determine
   the free set AFTER seeing the challenge. No independence across pairs. -/
namespace Collide37
open Finset
variable {I B Z : Type} [Fintype I] [Nonempty I] [DecidableEq B] [Fintype Z]

def neighbours (e : I → B) (i : I) : Finset I :=
  univ.filter fun j => e i ≠ e j

theorem weightedFree (e : I → B) (g : Z → I → I → Prop)
    [∀ z i j, Decidable (g z i j)]
    (F : Z → Finset I) [∀ z, Decidable (F z).Nonempty] (b : ℕ)
    (fixed : ∀ i j, e i ≠ e j →
      b * (univ.filter fun z => g z i j).card ≤ Fintype.card Z)
    (het : ∀ z, F z = ∅ ∨
      (2 ≤ (F z).card ∧ (∀ i ∈ F z, 1 ≤ Issue37.dist e (F z) i)))
    (free : ∀ z, ∀ i ∈ F z, ∀ j ∈ F z, g z i j) :
    b * (∑ z, if (F z).Nonempty then 2^(F z).card else 0) ≤
    3 * 2^Fintype.card I * Fintype.card Z := by
  classical
  let P := ∑ i, Issue37.dist e univ i
  let C := fun z => ∑ i, ((neighbours e i).filter fun j => g z i j).card
  obtain ⟨p,_,hp⟩ := exists_min_image univ (Issue37.dist e univ) univ_nonempty
  have lo : ∀ i, Issue37.dist e univ p ≤ Issue37.dist e univ i :=
    fun i => hp i (mem_univ i)
  have cap : b * ∑ z, C z ≤ P * Fintype.card Z := by
    dsimp only [C,P]
    rw [sum_comm, mul_sum, sum_mul]
    apply sum_le_sum
    intro i _
    change b * ∑ z, ((neighbours e i).filter fun j => g z i j).card ≤
      (neighbours e i).card * Fintype.card Z
    have eq (z : Z) : ((neighbours e i).filter fun j => g z i j).card =
        ∑ j ∈ neighbours e i, if g z i j then (1:ℕ) else 0 := by
      rw [←sum_filter]; simp
    simp_rw [eq]
    rw [sum_comm, mul_sum]
    have bound : (∑ j ∈ neighbours e i, b * ∑ z, if g z i j then (1:ℕ) else 0) ≤
        ∑ _j ∈ neighbours e i, Fintype.card Z := by
      apply sum_le_sum
      intro j hj
      rw [←sum_filter]
      simpa using fixed i j (mem_filter.mp hj).2
    simpa using bound
  have row (z : Z) : P * (if (F z).Nonempty then 2^(F z).card else 0) ≤
      3 * 2^Fintype.card I * C z := by
    split
    next hn =>
      have h := (het z).resolve_left hn.ne_empty
      have a := Issue37.charge_free e p (F z) lo h.1 h.2
      have lower : (∑ i ∈ F z, Issue37.dist e (F z) i) ≤ C z := by
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (F z)) (fun _ _ _ => Nat.zero_le _))
        apply sum_le_sum
        intro i hi
        apply card_le_card
        intro j hj
        obtain ⟨hj',ne⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ne⟩,free z i hi j hj'⟩
      have t : P ≤ 3 * 2^(Fintype.card I - (F z).card) * C z :=
        a.trans (Nat.mul_le_mul_left _ lower)
      apply (Nat.mul_le_mul_right (2^(F z).card) t).trans
      rw [mul_right_comm _ (C z), mul_assoc 3, ←pow_add, Nat.sub_add_cancel (card_le_univ _)]
    next => simp
  by_cases hP : P=0
  · have empty (z : Z) : ¬(F z).Nonempty := by
      intro hn
      have h := (het z).resolve_left hn.ne_empty
      obtain ⟨i,hi⟩ := hn
      have n : Issue37.dist e (F z) i ≤ Issue37.dist e univ i :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      have m : Issue37.dist e univ i ≤ P :=
        single_le_sum (f := Issue37.dist e univ) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have v := h.2 i hi
      omega
    simp [empty]
  have h := sum_le_sum (s := univ) (fun z _ => row z)
  rw [←mul_sum,←mul_sum] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hP)
  rw [mul_left_comm P]
  apply (Nat.mul_le_mul_left b h).trans
  rw [mul_left_comm b]
  exact (Nat.mul_le_mul_left _ cap).trans (le_of_eq (by ring))

/- Here e consists of a main vector and an audit tail. An ordered pair
   of unequal rows is charged to one exact preimage set of the hash. -/
variable {m d : ℕ}
abbrev Row (m d : ℕ) := (Fin m → ZMod 2) × (Fin d → ZMod 2)
abbrev Seed (m d : ℕ) := Fin (d+m-1) → ZMod 2

def meet (z : Seed m d) (a b : Row m d) : Prop :=
  Toe37.imageMap d (a.1-b.1) z = b.2-a.2

instance (z : Seed m d) (a b : Row m d) : Decidable (meet z a b) := by
  unfold meet
  infer_instance

theorem capPair (a b : Row m d) (ne : a ≠ b) :
    2^d * (univ.filter fun z => meet z a b).card ≤ Fintype.card (Seed m d) := by
  by_cases h : a.1 = b.1
  · have q : b.2-a.2 ≠ 0 := fun u => ne (Prod.ext h (sub_eq_zero.mp u).symm)
    have empty : (univ.filter fun z => meet z a b) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro z hz
      have w := (mem_filter.mp hz).2
      unfold meet at w
      rw [h,sub_self] at w
      exact q (by rw [←w]; ext i; simp [Toe37.imageMap])
    simp [empty]
  · have g := Toe37.mass (Toe37.imageMap d (a.1-b.1))
      (Toe37.onto _ (sub_ne_zero.mpr h)) (b.2-a.2)
    rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin,ZMod.card] at g
    exact le_of_eq g

/-- F is the realized free set on heterogeneous replies and is empty
    on all other replies. Weighted by the number of accepting choices. -/
theorem realSeeds (e : I → Row m d) (F : Seed m d → Finset I)
    [∀ z, Decidable (F z).Nonempty]
    (het : ∀ z, F z = ∅ ∨
      (2 ≤ (F z).card ∧ (∀ i ∈ F z, 1 ≤ Issue37.dist e (F z) i)))
    (free : ∀ z, ∀ i ∈ F z, ∀ j ∈ F z, meet z (e i) (e j)) :
    2^d * (∑ z, if (F z).Nonempty then 2^(F z).card else 0) ≤
    3 * 2^Fintype.card I * Fintype.card (Seed m d) :=
  weightedFree e (fun z i j => meet z (e i) (e j)) F (2^d)
    (fun i j h => capPair (e i) (e j) h) het free

end Collide37
#print axioms Collide37.realSeeds
#print axioms Collide37.weightedFree
