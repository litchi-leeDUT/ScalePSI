import Uniform

/-! Accepted mass is never renormalized. Candidates are allowed to depend on
the entire public shift X and on the fixed reference execution. -/
noncomputable section
namespace PSI
open Finset Polynomial
variable {K V I : Type} [Field K] [Fintype K] [Fintype V] [AddCommGroup V]
  [Module K V] [Fintype I]

lemma reindex_key (u : V) (f : V → K → ℝ) :
    avg (fun b => avg (fun k => f (b + k • u) k)) =
    avg (fun x => avg (fun k => f x k)) := by
  rw [avg_swap (fun b k => f (b + k • u) k), avg_swap f]
  exact avg_ext (fun k => avg_equiv (Equiv.addRight (k • u)) (fun x => f x k))

omit [Fintype K] [Field K] in
lemma card_union [DecidableEq K] (S : I → Finset K) (d : I → ℕ)
    (h : ∀ i, (S i).card ≤ d i) :
    (univ.biUnion S).card ≤ ∑ i, d i :=
  (card_biUnion_le).trans (sum_le_sum fun i _ => h i)

theorem key_budget [DecidableEq K] (u : V) (w : V → K → ℝ)
    (hw : ∀ x k, w x k ≤ 1)
    (bad : V → K → Prop) [∀ x k, Decidable (bad x k)]
    (S : V → I → Finset K) (d : I → ℕ)
    (sizes : ∀ x i, (S x i).card ≤ d i)
    (hit : ∀ x k, bad x k → ∃ i, k ∈ S x i) :
    avg (fun b => avg (fun k => if bad (b+k • u) k then w (b+k • u) k else 0)) ≤
    ((∑ i, d i : ℕ) : ℝ) / Fintype.card K := by
  rw [reindex_key u (fun x k => if bad x k then w x k else 0)]
  have hb (x : V) :
      avg (fun k => if bad x k then w x k else 0) ≤
      ((∑ i, d i : ℕ) : ℝ) / Fintype.card K := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    let A := univ.biUnion (S x)
    calc
      _ ≤ ∑ k : K, if k ∈ A then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro k _
        by_cases h : bad x k
        · obtain ⟨i,hi⟩ := hit x k h
          have ha : k ∈ A := mem_biUnion.mpr ⟨i,mem_univ i,hi⟩
          rw [if_pos h, if_pos ha]
          exact hw x k
        · rw [if_neg h]
          split <;> norm_num
      _ = (A.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_union (S x) d (sizes x)
  exact (avg_mono hb).trans (le_of_eq (avg_const _))

omit [Fintype K] in
lemma poly_candidates [DecidableEq K] (p : K[X]) (hp : p ≠ 0) :
    p.roots.toFinset.card ≤ p.natDegree ∧
    ∀ k, p.eval k = 0 → k ∈ p.roots.toFinset := by
  refine ⟨(Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p), ?_⟩
  intro k hk
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hk)

theorem polynomial_first_error [DecidableEq K] (u : V) (w : V → K → ℝ)
    (hw : ∀ x k, w x k ≤ 1)
    (bad : V → K → Prop) [∀ x k, Decidable (bad x k)]
    (p : V → I → K[X]) (d : I → ℕ)
    (hp : ∀ x i, p x i ≠ 0) (hd : ∀ x i, (p x i).natDegree ≤ d i)
    (first : ∀ x k, bad x k → ∃ i, (p x i).eval k = 0) :
    avg (fun b => avg (fun k => if bad (b+k • u) k then w (b+k • u) k else 0)) ≤
    ((∑ i, d i : ℕ) : ℝ) / Fintype.card K := by
  apply key_budget u w hw bad (fun x i => (p x i).roots.toFinset) d
  · exact fun x i => (poly_candidates _ (hp x i)).1.trans (hd x i)
  · intro x k h
    obtain ⟨i,hi⟩ := first x k h
    exact ⟨i,(poly_candidates _ (hp x i)).2 k hi⟩
end PSI
