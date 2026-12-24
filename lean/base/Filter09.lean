import Smoothing

/- Finite averages on the original mass. No lower bound on survival. -/
noncomputable section
namespace PSI.Filter09
open Finset
variable {K V Y : Type} [Field K] [Fintype K] [Fintype V] [AddCommGroup V] [Module K V]
  [DecidableEq Y] [Fintype Y]

def diff (w : K → ℝ) (f : V → Y) (y : Y) (u x : V) :=
  avg fun t => w t * (one (f (x+t • u)) y - prob f y)

theorem diagonalW (w : K → ℝ) (g : V → ℝ) (hz : avg g = 0) (t : K) :
    avg (fun s : K => avg (fun u => avg (fun x =>
      w t * g (x+t • u) * (w s * g (x+s • u))))) =
    w t ^ 2 * (avg (fun x => g x ^ 2) / (Fintype.card K : ℝ)) := by
  classical
  rw [← avg_same t, ← mul_avg]
  apply avg_ext
  intro s
  simp_rw [show ∀ x y : ℝ, w t*x*(w s*y) = (w t*w s)*(x*y) by intros; ring,
    mul_avg]
  by_cases h : t = s
  · subst s
    simp only [if_true, ← sq]
    have hs (u : V) : avg (fun x => g (x+t • u)^2) = avg (fun x => g x ^ 2) :=
      shift_mean (fun x => g x ^ 2) _
    simp_rw [hs, avg_const]
  · rw [if_neg h, two_mean g t s h, hz]
    simp

theorem moment (w : K → ℝ) (g : V → ℝ) (hz : avg g = 0) :
    avg (fun u => avg (fun x => (avg (fun t => w t * g (x+t • u)))^2)) =
    avg (fun t => w t ^ 2) * (avg (fun x => g x^2) / (Fintype.card K : ℝ)) := by
  let r (u x : V) (t : K) := w t * g (x+t • u)
  have h (u x : V) : (avg (r u x))^2 =
      avg (fun t => avg (fun s => r u x t * r u x s)) := by
    simp_rw [mul_avg, avg_mul, sq]
  change avg (fun u => avg (fun x => (avg (r u x))^2)) = _
  simp_rw [h]
  rw [swap_four (fun u x t s => r u x t * r u x s)]
  unfold r
  simp_rw [diagonalW w g hz, avg_mul]

omit [Fintype Y] in
theorem point (w : K → ℝ) (f : V → Y) (y : Y) :
    avg (fun u => avg (fun x => (diff w f y u x)^2)) =
    avg (fun t => w t ^ 2) * ((prob f y - prob f y ^ 2) / Fintype.card K) := by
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
  have h := moment w g hz
  rw [hv] at h
  exact h

theorem collision (w : K → ℝ) (f : V → Y) :
    avg (fun u => avg (fun x => ∑ y, (diff w f y u x)^2)) =
    avg (fun t => w t ^ 2) * ((1 - ∑ y, prob f y ^ 2) / Fintype.card K) := by
  simp_rw [avg_sum, point]
  rw [← mul_sum, ← sum_div, sum_sub_distrib, prob_sum]

omit [Fintype Y] in
theorem difference (w : K → ℝ) (f : V → Y) (y : Y) (u x : V) :
    diff w f y u x =
    avg (fun t => w t * one (f (x+t • u)) y) - avg w * prob f y := by
  unfold diff
  simp_rw [mul_sub, avg_sub, avg_mul]

theorem filtered128 (q : Fintype.card K = 2^128)
    (w : K → ℝ) (hw : ∀ t, w t ∈ Set.Icc (0:ℝ) 1) (f : V → Y) (d : V → Y) :
    avg (fun u => avg (fun x => |diff w f (d u) u x|)) / 2 ≤ 1 / (2:ℝ)^65 := by
  have h : (avg (fun u => avg (fun x => |diff w f (d u) u x|))) ^ 2 ≤
      1 / (Fintype.card K : ℝ) := by
    refine (sq_avg_le _).trans ?_
    calc
      _ ≤ avg (fun u => avg (fun x => ∑ y, (diff w f y u x)^2)) := by
        apply avg_mono
        intro u
        refine (sq_avg_le _).trans (avg_mono ?_)
        intro x
        rw [sq_abs]
        exact single_le_sum (f:=fun y => (diff w f y u x)^2)
          (fun _ _ => sq_nonneg _) (mem_univ (d u))
      _ ≤ _ := by
        rw [collision]
        have hw' : avg (fun t => w t ^ 2) ≤ 1 := by
          calc
            _ ≤ avg (fun _ : K => (1:ℝ)) := by
              apply avg_mono
              intro t
              rw [sq]
              exact (mul_le_of_le_one_right (hw t).1 (hw t).2).trans (hw t).2
            _ = _ := avg_const _
        refine (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self (1:ℝ) (sum_nonneg
            (s:=univ) (f:=fun y => prob f y ^ 2) (fun _ _ => sq_nonneg _)))
            (show (0:ℝ) ≤ Fintype.card K by positivity))
          (avg_nonneg (fun t => sq_nonneg (w t)))).trans ?_
        exact mul_le_of_le_one_left (by positivity) hw'
  have h' := (Real.le_sqrt (y:=(1 / (Fintype.card K : ℝ)))
    (avg_nonneg (fun u => avg_nonneg (fun x => abs_nonneg (diff w f (d u) u x))))
    (by positivity)).mpr h
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
    show (Fintype.card K : ℝ) = ((2:ℝ)^64)^2 by rw [q]; norm_num,
    Real.sqrt_sq (by positivity)] at h'
  exact (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

end PSI.Filter09
#print axioms PSI.Filter09.moment
#print axioms PSI.Filter09.collision
#print axioms PSI.Filter09.difference
#print axioms PSI.Filter09.filtered128
