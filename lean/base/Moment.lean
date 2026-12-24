import Uniform

/-! Pairwise independence of two distinct points on a uniform affine line. -/
noncomputable section
namespace PSI
open Finset
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def twoPoints (t s : K) (h : t ≠ s) : (V × V) ≃ (V × V) where
  toFun p := (p.2 + t • p.1, p.2 + s • p.1)
  invFun w := ((t-s)⁻¹ • (w.1 - w.2), w.1 - t • ((t-s)⁻¹ • (w.1 - w.2)))
  left_inv := by
    rintro ⟨u,x⟩
    dsimp
    rw [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr h)]
    simp
  right_inv := by
    rintro ⟨a,b⟩
    dsimp
    refine Prod.ext (by simp) ?_
    dsimp
    rw [show ∀ x y z : V, x - y + z = x - (y-z) by intros; abel, ← sub_smul, smul_inv_smul₀ (sub_ne_zero.mpr h)]
    abel

variable [Fintype V] [Fintype K]

omit [Fintype K] in
lemma two_mean (g : V → ℝ) (t s : K) (h : t ≠ s) :
    avg (fun u => avg (fun x => g (x+t • u) * g (x+s • u))) = (avg g)^2 := by
  rw [← avg_prod]
  have hi := avg_equiv (twoPoints (V:=V) t s h) (fun w => g w.1 * g w.2)
  change _ = avg (fun w : V × V => g w.1 * g w.2) at hi
  rw [← show avg (fun u : V × V => g u.1 * g u.2) = avg g ^ 2 from by
    rw [avg_prod (fun i j => g i * g j)]
    simp_rw [mul_avg, avg_mul]
    ring]
  exact hi

lemma shift_mean (g : V → ℝ) (v : V) :
    avg (fun x => g (x+v)) = avg g := avg_equiv (Equiv.addRight v) g

lemma diagonal (g : V → ℝ) (hz : avg g = 0) (t : K) :
    avg (fun s : K => avg (fun u => avg (fun x => g (x+t • u) * g (x+s • u)))) =
    avg (fun x => g x ^ 2) / (Fintype.card K : ℝ) := by
  classical
  rw [← avg_same t]
  apply avg_ext
  intro s
  by_cases h : t = s
  · subst s
    simp only [if_true, ← sq]
    have hs (u : V) : avg (fun x => g (x+t • u)^2) = avg (fun x => g x ^ 2) :=
      shift_mean (fun x => g x ^ 2) _
    simp_rw [hs, avg_const]
  · rw [if_neg h, two_mean g t s h, hz]
    norm_num

lemma swap_four {A B : Type} [Fintype A] [Fintype B] (f : A → A → B → B → ℝ) :
    avg (fun u => avg (fun x => avg (fun t => avg (fun s => f u x t s)))) =
    avg (fun t => avg (fun s => avg (fun u => avg (fun x => f u x t s)))) := by
  simp only [avg, ← sum_div]
  conv_lhs =>
    enter [1,1,1,1,2,u]
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    enter [1,1,1,1,2,t,2,u]
    rw [sum_comm]
  conv_lhs =>
    enter [1,1,1,1,2,t]
    rw [sum_comm]
  ring

lemma line_moment (g : V → ℝ) (hz : avg g = 0) :
    avg (fun u => avg (fun x => (avg (fun t : K => g (x+t • u)))^2)) =
    avg (fun x => g x^2) / (Fintype.card K : ℝ) := by
  have h (u x : V) : (avg (fun t : K => g (x+t • u)))^2 =
      avg (fun t : K => avg (fun s : K => g (x+t • u) * g (x+s • u))) := by
    simp_rw [mul_avg, avg_mul, sq]
  simp_rw [h]
  rw [swap_four (fun u x (t s : K) => g (x+t • u) * g (x+s • u))]
  simp_rw [diagonal g hz, avg_const]

end PSI
