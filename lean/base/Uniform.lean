import Mathlib

/-! Finite uniform experiments. No cryptographic axioms. -/
noncomputable section
namespace PSI
open Finset
variable {A B : Type} [Fintype A] [Fintype B]

def avg (f : A → ℝ) := (∑ i, f i) / (Fintype.card A : ℝ)

lemma avg_ext {f g : A → ℝ} (h : ∀ i, f i = g i) : avg f = avg g := by
  rw [funext h]

lemma avg_mono {f g : A → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

@[simp] lemma avg_const [Nonempty A] (r : ℝ) : avg (fun _ : A => r) = r := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [avg, mul_comm, hc]

lemma avg_nonneg {f : A → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

lemma avg_add (f g : A → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : A → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_mul (f : A → ℝ) (b : ℝ) :
    avg (fun i => f i * b) = avg f * b := by
  unfold avg
  rw [← sum_mul, div_mul_eq_mul_div]

lemma mul_avg (b : ℝ) (f : A → ℝ) :
    avg (fun i => b * f i) = b * avg f := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

lemma avg_sum (f : A → B → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

lemma avg_prod (f : A → B → ℝ) :
    avg (fun p : A × B => f p.1 p.2) = avg (fun i => avg (f i)) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← sum_div]
  ring

lemma avg_swap (f : A → B → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg, ← sum_div, div_div_eq_mul_div]
  rw [sum_comm]
  ring

lemma avg_equiv (e : A ≃ B) (f : B → ℝ) :
    avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

lemma sq_avg_le [Nonempty A] (f : A → ℝ) :
    (avg f)^2 ≤ avg (fun i => f i ^ 2) := by
  have h := avg_nonneg (A := A) (f := fun i => f i ^ 2 - f i * (2 * avg f) + (avg f)^2)
    (fun i => by dsimp; nlinarith [sq_nonneg (f i - avg f)])
  rw [avg_add, avg_sub, avg_mul, avg_const] at h
  nlinarith

lemma avg_abs_le (f : A → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card A by positivity)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs f _) (by positivity)

lemma avg_same [DecidableEq A] (i : A) (z : ℝ) :
    avg (fun j => if i = j then z else 0) = z / (Fintype.card A : ℝ) := by
  simp [avg]

end PSI
