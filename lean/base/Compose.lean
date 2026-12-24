import Smoothing
import FirstError

/-! Distinguishing games after an arbitrary fixed filter.
The ideal continuation only sees the shifted public mask. -/
noncomputable section
namespace PSI
variable {V Y K I : Type} [AddCommGroup V] [Fintype V] [DecidableEq Y]
  [Field K] [Fintype K] [Module K V] [Fintype I]

def kept (f : V → Y) (d : V → Y) (C : V → V → K → ℝ) : ℝ :=
  avg fun u => avg fun b => avg fun k => one (f b) (d u) * C u (b + k • u) k

def free (f : V → Y) (d : V → Y) (Z : V → V → ℝ) : ℝ :=
  avg fun u => avg fun x => prob f (d u) * Z u x

lemma decouple (f : V → Y) (d : V → Y) (Z : V → V → ℝ) :
    kept f d (fun u x (_ : K) => Z u x) =
      avg (fun u => avg (fun x => line K f (d u) u x * Z u x)) := by
  apply avg_ext
  intro u
  simp_rw [line, ← avg_mul]
  rw [avg_swap (fun b (k : K) => one (f b) (d u) * Z u (b+k • u)),
      avg_swap (fun x (t : K) => one (f (x+t • u)) (d u) * Z u x)]
  have h (k : K) : avg (fun b => one (f b) (d u) * Z u (b+k • u)) =
      avg (fun x => one (f (x + (-k) • u)) (d u) * Z u x) := by
    rw [← shift_mean (fun x => one (f (x + (-k) • u)) (d u) * Z u x) (k • u)]
    simp [neg_smul]
  have he := avg_equiv (Equiv.neg K)
    (fun t : K => avg (fun x => one (f (x+t • u)) (d u) * Z u x))
  simp_rw [h]
  exact he

lemma line_avg (f : V → Y) (y : Y) (u : V) :
    avg (fun x => line K f y u x) = prob f y := by
  unfold line
  rw [avg_swap (fun x (t : K) => one (f (x+t • u)) y)]
  have h (t : K) : avg (fun x => one (f (x+t • u)) y) = prob f y :=
    shift_mean (fun x => one (f x) y) _
  simp_rw [h, avg_const]

lemma centered_bound (g z : V → ℝ) (hz : ∀ x, z x ∈ Set.Icc (0:ℝ) 1) :
    |avg (fun x => g x * z x) - avg (fun x => avg g * z x)| ≤
      avg (fun x => |g x - avg g|) / 2 := by
  have h : avg (fun x => g x * z x) - avg (fun x => avg g * z x) =
      avg (fun x => (g x - avg g) * (z x - 1/2)) := by
    have hf (x : V) : (g x - avg g) * (z x - 1/2) =
        (g x * z x - avg g * z x) - (g x - avg g) * (1/2) := by ring
    rw [show avg (fun x => (g x - avg g) * (z x - 1/2)) = _ from avg_ext hf, avg_sub, avg_sub, avg_mul, avg_sub, avg_const]
    ring
  rw [h, div_eq_mul_one_div (avg _), ← avg_mul]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro x
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨hl,hu⟩ := hz x
  rw [abs_le]
  constructor <;> linarith

theorem observer_shift (f : V → Y) (d : V → Y) (Z : V → V → ℝ)
    (hz : ∀ u x, Z u x ∈ Set.Icc (0:ℝ) 1) :
    |kept f d (fun u x (_ : K) => Z u x) - free f d Z| ≤ shiftTV K f d := by
  rw [decouple]
  unfold free shiftTV
  rw [← avg_sub, div_eq_mul_one_div, ← avg_mul]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro u
  have h := centered_bound (fun x => line K f (d u) u x) (Z u) (hz u)
  rw [line_avg, div_eq_mul_one_div] at h
  exact h

open Polynomial
theorem first_then_shift [DecidableEq K]
    (f : V → Y) (d : V → Y) (C : V → V → K → ℝ) (Z : V → V → ℝ)
    (hc : ∀ u x k, C u x k ∈ Set.Icc (0:ℝ) 1)
    (hz : ∀ u x, Z u x ∈ Set.Icc (0:ℝ) 1)
    (p : V → V → I → K[X]) (deg : I → ℕ)
    (ne : ∀ u x i, p u x i ≠ 0)
    (hd : ∀ u x i, (p u x i).natDegree ≤ deg i)
    (first : ∀ u x k, C u x k ≠ Z u x → ∃ i, (p u x i).eval k = 0) :
    |kept f d C - free f d Z| ≤
      ((∑ i, deg i : ℕ) : ℝ) / Fintype.card K + shiftTV K f d := by
  classical
  refine (abs_sub_le (kept f d C) (kept f d (fun u x (_ : K) => Z u x)) _).trans
    (add_le_add ?_ (observer_shift f d Z hz))
  unfold kept
  rw [← avg_sub, ← avg_const (A:=V) (((∑ i, deg i : ℕ) : ℝ) / Fintype.card K)]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro u
  let bad := fun x k => C u x k ≠ Z u x
  have hh := polynomial_first_error u (fun _ (_ : K) => (1:ℝ))
    (fun _ _ => le_rfl) bad (p u) deg (ne u) (hd u) (first u)
  rw [← avg_sub]
  refine (avg_abs_le _).trans (le_trans (avg_mono ?_) hh)
  intro b
  rw [← avg_sub]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro k
  by_cases e : C u (b+k • u) k = Z u (b+k • u)
  · simp [bad,e]
  · rw [if_pos (show bad (b+k • u) k from e)]
    obtain ⟨l,r⟩ := hc u (b+k • u) k
    obtain ⟨l',r'⟩ := hz u (b+k • u)
    unfold one
    split
    · simp only [one_mul]; rw [abs_le]; constructor <;> linarith
    · norm_num

end PSI
