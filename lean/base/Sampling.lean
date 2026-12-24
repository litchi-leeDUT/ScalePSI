import Proof
import Blocks
import Protocol
/-! Uniform simulated proof responses, low-bit testing with a common field
multiplier, and final output refresh with an arbitrary post-reveal decision. -/
noncomputable section
namespace PSI
open Polynomial Finset
open scoped Classical
variable {K I : Type} [Field K] [Fintype K] [Fintype I]

instance padFinite (D : ℕ) : Fintype (Pad K D) :=
  Fintype.ofInjective (fun r : Pad K D => fun i : Fin (D+1) => r.val.coeff i.val)
   (by
     intro x y he
     apply Subtype.ext
     ext m
     by_cases h : m < D+1
     · exact congrFun he ⟨m,h⟩
     · have hd : D < m := by omega
       rw [coeff_eq_zero_of_natDegree_lt (x.property.trans_lt hd),
         coeff_eq_zero_of_natDegree_lt (y.property.trans_lt hd)])

def fiberFinite {D : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ D+1) :
    Fintype (Fiber D c (p.eval c)) :=
  Fintype.ofEquiv _ (Equiv.ofBijective _ (response_bijection c p hp))

theorem uniform_response {D : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ D+1)
    (z : Fiber D c (p.eval c) → ℝ) :
    letI := fiberFinite c p hp
    avg (fun r : Pad K D => z (respond c p hp r)) = avg z := by
  letI := fiberFinite c p hp
  exact avg_equiv (Equiv.ofBijective _ (response_bijection c p hp)) z

theorem low_bit_error (v : I → K) (zeroSet : Finset K) :
    avg (fun γ : K => hit (fun t => ∃ i, v i ≠ 0 ∧ t * v i ∈ zeroSet) γ) ≤
      (Fintype.card I : ℝ) * (zeroSet.card / (Fintype.card K : ℝ)) := by
  let A := fun i t => hit (fun x => v i ≠ 0 ∧ x * v i ∈ zeroSet) t
  have bound (i : I) : avg (A i) ≤ zeroSet.card / (Fintype.card K : ℝ) := by
    by_cases hi : v i = 0
    · simp only [A,hit,hi,ne_eq,not_true_eq_false,false_and,if_false,avg_const]
      positivity
    · let e : K ≃ K := ⟨fun x => x*v i,fun x => x/v i,fun x => mul_div_cancel_right₀ x hi,
        fun x => div_mul_cancel₀ x hi⟩
      let φ := fun x => hit (fun y => y ∈ zeroSet) x
      have h1 : A i = fun x => φ (e x) := by
        ext x
        simp [A,φ,hit,e,hi]
      rw [h1,avg_equiv e]
      have he : φ = fun x => if x ∈ zeroSet then (1:ℝ) else 0 := by
        funext x
        by_cases hx : x ∈ zeroSet <;> simp [φ,hit,hx]
      rw [he,avg,← sum_filter]
      simp
  have point (t : K) : hit (fun u => ∃ i, v i ≠ 0 ∧ u * v i ∈ zeroSet) t ≤
      ∑ i, A i t := by
    unfold hit
    split
    · next h =>
      obtain ⟨i,hi⟩ := h
      rw [show (1:ℝ) = A i t from (if_pos hi).symm]
      exact single_le_sum (f:=fun i => A i t) (fun _ _ => hit_ge _ _) (mem_univ i)
    · exact sum_nonneg (fun _ _ => hit_ge _ _)
  refine (avg_mono point).trans ?_
  rw [avg_sum (fun t i => A i t)]
  exact (sum_le_sum (fun i _ => bound i)).trans (by simp)

theorem refresh_coupling [CharP K 2] (a h l t z c k : K)
    (hv : a+h=z) (hm : l+t=(c+k)*z) (obs : K × K → K × K → K × K → ℝ) :
    avg (fun r : K × K => obs r (a+r.1,l+r.2) (h+r.1,t+r.2)) =
    avg (fun y : K × K => obs (y.1+a,y.2+l) y (z+y.1,(c+k)*z+y.2)) := by
  rw [← shift_mean (fun r : K × K => obs r (a+r.1,l+r.2) (h+r.1,t+r.2)) (a,l)]
  apply avg_ext
  intro y
  obtain ⟨ha,hl,hh,ht⟩ := refreshed a h l t z y.1 y.2 c k hv hm
  simp only [Prod.fst_add,Prod.snd_add,ha,hl,hh,ht]
  rfl
end PSI
