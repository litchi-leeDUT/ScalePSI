import Moment

/-! Nonlinear filters with a direction-dependent target, including the abort mass. -/
noncomputable section
namespace PSI
open Finset
variable {K V Y : Type} [Field K] [Fintype K] [Fintype V] [AddCommGroup V] [Module K V]
  [DecidableEq Y] [Fintype Y]

def one (a b : Y) : ℝ := if a = b then 1 else 0
def prob (f : V → Y) (y : Y) := avg (fun x => one (f x) y)
def line (K : Type) [Field K] [Fintype K] [Module K V] (f : V → Y) (y : Y) (u x : V) :=
  avg (fun t : K => one (f (x+t • u)) y)

omit [Fintype Y] in
lemma point_variance (f : V → Y) (y : Y) :
    avg (fun u => avg (fun x => (line K f y u x - prob f y)^2)) =
    (prob f y - prob f y ^ 2) / Fintype.card K := by
  let g := fun x => one (f x) y - prob f y
  have hz : avg g = 0 := by
    unfold g
    rw [avg_sub, avg_const]
    exact sub_self _
  have hv : avg (fun x => g x ^ 2) = prob f y - prob f y ^ 2 := by
    have he (x : V) : g x ^ 2 =
        one (f x) y - one (f x) y * (2 * prob f y) + prob f y ^ 2 := by
      unfold g one
      split <;> ring
    simp_rw [he]
    rw [avg_add, avg_sub, avg_mul, avg_const]
    unfold prob
    ring
  have h := line_moment (K:=K) g hz
  rw [hv] at h
  have hex (u x : V) : avg (fun t : K => g (x+t • u)) = line K f y u x - prob f y := by
    unfold g
    rw [avg_sub, avg_const]; rfl
  simp_rw [hex] at h
  exact h

omit [AddCommGroup V] in
lemma prob_sum [Nonempty V] (f : V → Y) : ∑ y, prob f y = 1 := by
  unfold prob
  rw [← avg_sum (fun x y => one (f x) y)]
  simp [one]

lemma collision_formula (f : V → Y) :
    avg (fun u => avg (fun x => ∑ y, (line K f y u x - prob f y)^2)) =
      (1 - ∑ y, prob f y ^ 2) / Fintype.card K := by
  simp_rw [avg_sum, point_variance]
  rw [← sum_div, sum_sub_distrib, prob_sum]

lemma twice_tv_sq (f : V → Y) (target : V → Y) :
    (avg (fun u => avg (fun x => |line K f (target u) u x - prob f (target u)|))) ^ 2 ≤
       1 / (Fintype.card K : ℝ) := by
  refine (sq_avg_le _).trans ?_
  calc
    _ ≤ avg (fun u => avg (fun x => ∑ y, (line K f y u x - prob f y)^2)) := by
      apply avg_mono
      intro u
      refine (sq_avg_le _).trans (avg_mono ?_)
      intro x
      rw [sq_abs]
      exact single_le_sum (f:=fun y => (line K f y u x - prob f y)^2)
        (fun _ _ => sq_nonneg _) (mem_univ (target u))
    _ ≤ _ := by
      rw [collision_formula]
      exact div_le_div_of_nonneg_right (sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _)))
        (by positivity)

def shiftTV (K : Type) [Field K] [Fintype K] [Module K V] (f : V → Y) (target : V → Y) :=
  avg (fun u => avg (fun x => |line K f (target u) u x - prob f (target u)|)) / 2

theorem arbitrary_filter (f : V → Y) (target : V → Y) :
    shiftTV K f target ≤ 1 / (2 * Real.sqrt (Fintype.card K : ℝ)) := by
  have h := Real.le_sqrt (y:=(1 / (Fintype.card K : ℝ))) (avg_nonneg (fun u => avg_nonneg (fun x =>
    abs_nonneg (line K f (target u) u x - prob f (target u))))) (by positivity)
    |>.mpr (twice_tv_sq (K:=K) f target)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at h
  unfold shiftTV
  rw [mul_comm (2:ℝ), ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem nonlinear128 (q : Fintype.card K = 2^128) (f : V → Y) (target : V → Y) :
    shiftTV K f target ≤ 1 / (2:ℝ)^65 := by
  refine (arbitrary_filter (K:=K) f target).trans ?_
  have hs : Real.sqrt (Fintype.card K : ℝ) = 2^64 := by
    rw [show (Fintype.card K : ℝ) = ((2:ℝ)^64)^2 by rw [q]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hs]
  norm_num
end PSI
