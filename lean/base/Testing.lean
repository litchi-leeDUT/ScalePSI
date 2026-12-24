import FirstError
import Smoothing
import Proof

/-! One- and two-variable random tests. Neither points nor polynomials
are sampled conditionally on success. -/
noncomputable section
namespace PSI
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
lemma roots_test {T : Type} [Fintype T] (draw : T → K) (hd : Function.Injective draw)
    (p : K[X]) (hp : p ≠ 0) :
    avg (fun i => one (p.eval (draw i)) 0) ≤ p.natDegree / (Fintype.card T : ℝ) := by
  let S := univ.filter fun i => p.eval (draw i) = 0
  have hh : S.image draw ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (poly_candidates p hp).2 _ (mem_filter.mp hi).2
  have hc := (card_le_card hh).trans (poly_candidates p hp).1
  rw [card_image_of_injective _ hd] at hc
  unfold avg one
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [S,sum_boole] using (show (S.card : ℝ) ≤ p.natDegree from by exact_mod_cast hc)

theorem bivariate_test (p : K[X][X]) (hp : p ≠ 0) (D : ℕ)
    (bound : p.natDegree + p.leadingCoeff.natDegree ≤ D) :
    avg (fun u : K => avg (fun a : K => one ((p.map (evalRingHom u)).eval a) 0)) ≤
    D / (Fintype.card K : ℝ) := by
  have point (u : K) :
      avg (fun a : K => one ((p.map (evalRingHom u)).eval a) 0) ≤
      one (p.leadingCoeff.eval u) 0 + p.natDegree / (Fintype.card K : ℝ) := by
    by_cases h : p.leadingCoeff.eval u = 0
    · rw [show one (p.leadingCoeff.eval u) 0 = 1 from if_pos h]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [← avg_const (A:=K) 1]
      apply avg_mono
      intro a
      unfold one
      split <;> norm_num
    · have hn : p.map (evalRingHom u) ≠ 0 := by
        intro he
        apply h
        have hc := congrArg (fun r : K[X] => r.coeff p.natDegree) he
        change (p.map (evalRingHom u)).coeff p.natDegree = (0:K[X]).coeff p.natDegree at hc
        rw [coeff_map,coeff_zero] at hc
        exact hc
      rw [show one (p.leadingCoeff.eval u) 0 = 0 from if_neg h,zero_add]
      refine (roots_test id Function.injective_id _ hn).trans ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr natDegree_map_le) (by positivity)
  refine (avg_mono point).trans ?_
  rw [avg_add,avg_const]
  have hl := roots_test id Function.injective_id p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)
  refine (add_le_add hl le_rfl).trans ?_
  rw [← add_div,add_comm,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

theorem response_sound (p r : K[X]) (d : ℕ)
    (hd : p.coeff d ≠ 0) (hu : p.natDegree ≤ d) (hr : r.natDegree < d) :
    avg (fun k => one ((p-r).eval k) 0) ≤ d / (Fintype.card K : ℝ) := by
  refine (roots_test id Function.injective_id _ (leading_error p r hd hr)).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((natDegree_sub_le _ _).trans (max_le hu (le_of_lt hr)))) (by positivity)

omit [Fintype K] in
lemma encoding_unique {d : ℕ} (points : Fin d → K) (hp : Function.Injective points)
    (p r : K[X]) (hu : p.natDegree < d) (hr : r.natDegree < d)
    (eq : ∀ i, p.eval (points i) = r.eval (points i)) : p = r := by
  apply eq_of_degrees_lt_of_eval_index_eq univ (hp.injOn)
  · simpa using degree_le_natDegree (p:=p) |>.trans_lt (WithBot.coe_lt_coe.mpr hu)
  · simpa using degree_le_natDegree (p:=r) |>.trans_lt (WithBot.coe_lt_coe.mpr hr)
  · exact fun i _ => eq i
end PSI
