import Filter09
import Oracle

/- Weighted, unnormalised measures. Neither rejection nor the output key
is conditioned away. All tests may depend on later observations. -/
noncomputable section
namespace PSI.Cut39
open Finset
abbrev UnitScore (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1
def toll : ℝ := 1 / (2:ℝ)^65

variable {A B : Type} [Fintype A] [Fintype B]

lemma centered (a b r : A → B → ℝ)
    (same : ∀ u, avg (a u) = avg (b u))
    (hr : ∀ u x, UnitScore (r u x)) :
    |avg (fun u => avg (fun x => a u x * r u x)) -
      avg (fun u => avg (fun x => b u x * r u x))| ≤
      avg (fun u => avg (fun x => |a u x - b u x|)) / 2 := by
  have mid (u : A) :
      avg (fun x => a u x * r u x) - avg (fun x => b u x * r u x) =
      avg (fun x => (a u x - b u x) * (r u x - 1/2)) := by
    simp_rw [sub_mul, mul_sub, avg_sub, avg_mul, same u]
    ring
  rw [← avg_sub]
  simp_rw [mid]
  refine (avg_abs_le _).trans ?_
  conv_rhs => rw [div_eq_mul_inv, ← avg_mul]
  apply avg_mono
  intro u
  refine (avg_abs_le _).trans ?_
  conv_rhs => rw [← avg_mul]
  apply avg_mono
  intro x
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [(hr u x).1,(hr u x).2]

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] in
lemma cross (g h : V → ℝ) (t s : K) (ne : t ≠ s) :
    avg (fun u => avg (fun x => g (x+t • u) * h (x+s • u))) = avg g * avg h := by
  rw [← avg_prod]
  have he := avg_equiv (twoPoints (V:=V) t s ne) (fun w => g w.1 * h w.2)
  refine he.trans ?_
  rw [avg_prod (fun i j => g i * h j)]
  simp_rw [mul_avg, avg_mul]

lemma diagonalFamily (g : K → V → ℝ) (hz : ∀ t, avg (g t) = 0) (t : K) :
    avg (fun s => avg (fun u => avg (fun x => g t (x+t • u) * g s (x+s • u)))) =
    avg (fun x => g t x ^ 2) / (Fintype.card K : ℝ) := by
  classical
  rw [← avg_same t]
  apply avg_ext
  intro s
  by_cases e : t = s
  · subst s
    simp only [if_true, ← sq]
    have hs (u : V) : avg (fun x => g t (x+t • u)^2) = avg (fun x => g t x ^ 2) :=
      shift_mean (fun x => g t x ^ 2) _
    simp_rw [hs, avg_const]
  · rw [if_neg e, cross (g t) (g s) t s e, hz]
    ring

lemma momentFamily (g : K → V → ℝ) (hz : ∀ t, avg (g t) = 0) :
    avg (fun u => avg (fun x => (avg (fun t => g t (x+t • u)))^2)) =
    avg (fun t => avg (fun x => g t x^2)) / (Fintype.card K : ℝ) := by
  let r (u x : V) (t : K) := g t (x+t • u)
  have h (u x : V) : (avg (r u x))^2 =
      avg (fun t => avg (fun s => r u x t * r u x s)) := by
    simp_rw [mul_avg, avg_mul, sq]
  change avg (fun u => avg (fun x => (avg (r u x))^2)) = _
  simp_rw [h]
  rw [swap_four (fun u x t s => r u x t * r u x s)]
  unfold r
  simp_rw [diagonalFamily g hz]
  simp_rw [div_eq_mul_inv,avg_mul]

def mass (s : K → V → ℝ) := avg (fun t => avg (s t))
def density (s : K → V → ℝ) (w u e : V) := avg (fun t => s t (e + w + t • u))

lemma density_total (s : K → V → ℝ) (w u : V) :
    avg (density s w u) = mass s := by
  unfold density mass
  rw [avg_swap]
  apply avg_ext
  intro t
  simp_rw [add_assoc]
  exact shift_mean _ _

lemma compress128 (hc : Fintype.card K = 2^128)
    (s : K → V → ℝ) (hs : ∀ t v, UnitScore (s t v)) (w : V)
    (r : V → V → ℝ) (hr : ∀ u e, UnitScore (r u e)) :
    |avg (fun u => avg (fun e => density s w u e * r u e)) -
     avg (fun u => avg (fun e => mass s * r u e))| ≤ toll := by
  refine (centered (density s w) (fun _ _ => mass s) r
    (fun u => by rw [density_total,avg_const]) hr).trans ?_
  let g (t : K) (v : V) := s t (v+w) - avg (s t)
  have hz (t : K) : avg (g t) = 0 := by
    unfold g
    rw [avg_sub,avg_const,shift_mean,sub_self]
  have gb (t : K) (v : V) : g t v ^ 2 ≤ 1 := by
    have y : UnitScore (avg (s t)) := Sim.unit_avg _ (hs t)
    have H : -1 ≤ g t v ∧ g t v ≤ 1 := by
      unfold g
      constructor <;> linarith [y.1,y.2,(hs t (v+w)).1,(hs t (v+w)).2]
    have ha : |g t v| ≤ 1 := abs_le.mpr H
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hg (u x : V) : density s w u x - mass s = avg (fun t => g t (x+t • u)) := by
    unfold density g mass
    simp_rw [avg_sub,add_right_comm x w]
  simp_rw [hg]
  have h : (avg (fun u => avg (fun x => |avg (fun t => g t (x+t • u))|))) ^ 2 ≤
      1 / (Fintype.card K : ℝ) := by
    refine (sq_avg_le _).trans ?_
    refine le_trans (b:=avg (fun u => avg (fun x => (avg (fun t => g t (x+t • u)))^2))) ?_ ?_
    · apply avg_mono
      intro u
      refine (sq_avg_le _).trans ?_
      simp only [sq_abs,le_refl]
    rw [momentFamily g hz]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (avg_mono (g:=fun _ => (1:ℝ)) ?_).trans (le_of_eq (avg_const _))
    intro t
    exact (avg_mono (gb t)).trans (le_of_eq (avg_const _))
  have h' := (Real.le_sqrt (y:=(1 / (Fintype.card K : ℝ)))
    (avg_nonneg (fun u => avg_nonneg (fun x => abs_nonneg (avg (fun t => g t (x+t • u)))))) (by positivity)).mpr h
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,
    show (Fintype.card K : ℝ) = ((2:ℝ)^64)^2 by rw [hc]; norm_num,
    Real.sqrt_sq (by positivity)] at h'
  exact (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [toll])

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def filterMass (wt : K → ℝ) (f : V → Y) (d : V → Y) (u x : V) :=
  avg (fun t => wt t * one (f (x+t • u)) (d u))

omit [Fintype Y] in
lemma filtered_total (wt : K → ℝ) (f : V → Y) (d : V → Y) (u : V) :
    avg (filterMass wt f d u) = avg wt * prob f (d u) := by
  unfold filterMass
  rw [avg_swap,← avg_mul]
  apply avg_ext
  intro t
  rw [mul_avg]
  exact congrArg (fun y => wt t * y) (shift_mean (fun x => one (f x) (d u)) (t • u))

lemma shift128 (hc : Fintype.card K = 2^128)
    (wt : K → ℝ) (hw : ∀ t, UnitScore (wt t)) (f : V → Y) (d : V → Y)
    (r : V → V → ℝ) (hr : ∀ u x, UnitScore (r u x)) :
    |avg (fun u => avg (fun x => filterMass wt f d u x * r u x)) -
     avg (fun u => avg (fun x => (avg wt * prob f (d u)) * r u x))| ≤ toll := by
  refine (centered (filterMass wt f d) (fun u _ => avg wt * prob f (d u)) r
    (fun u => by rw [filtered_total,avg_const]) hr).trans ?_
  have h := Filter09.filtered128 hc wt hw f d
  simp_rw [Filter09.difference] at h
  exact h
end PSI.Cut39
