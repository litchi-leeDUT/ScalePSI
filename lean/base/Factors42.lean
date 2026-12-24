import Mix42
noncomputable section
namespace PSI.Window42
open Cut39 Finset
open scoped Classical
variable {I K X : Type} [Fintype I] [Fintype K]

abbrev Weights (I K : Type) := I → K → ℝ
def unitW : Weights I K := fun _ _ => 1
def valid (p : Weights I K) := ∀ i t, UnitScore (p i t)
def weight (p : Weights I K) (k : I → K) := ∏ i, p i (k i)
def mark (p : Weights I K) (i : I) (a : K → ℝ) : Weights I K :=
  fun j t => p j t * if j = i then a t else 1

omit [Fintype K] in
lemma unitWeight (k : I → K) : weight unitW k = 1 := by simp [weight,unitW]
omit [Fintype I] [Fintype K] in
lemma unitValid : valid (unitW : Weights I K) := fun _ _ => ⟨zero_le_one,le_rfl⟩
omit [Fintype I] [Fintype K] in
theorem markValid {p : Weights I K} (hp : valid p) (i : I) (a : K → ℝ)
    (ha : ∀ t, UnitScore (a t)) : valid (mark p i a) := by
  intro j t
  by_cases h : j = i
  · rw [mark, if_pos h]
    exact ⟨mul_nonneg (hp _ _).1 (ha _).1,mul_le_one₀ (hp _ _).2 (ha _).1 (ha _).2⟩
  · simpa [mark,h] using hp j t

omit [Fintype K] in
lemma applyMark (p : Weights I K) (k : I → K) (i : I) (a : K → ℝ) :
    weight (mark p i a) k = weight p k * a (k i) := by
  unfold weight mark
  rw [prod_mul_distrib,Fintype.prod_ite_eq' i (fun j => a (k j))]

omit [Fintype K] in
lemma weightOK {p : Weights I K} (hp : valid p) (k : I → K) : UnitScore (weight p k) :=
  ⟨prod_nonneg fun i _ => (hp i _).1,
   prod_le_one (fun i _ => (hp i (k i)).1) (fun i _ => (hp i (k i)).2)⟩

/-- A product identity is proved, rather than assuming a posterior prior. -/
lemma split (p : Weights I K) :
    avg (weight p) = ∏ i, avg (p i) := by
  unfold avg weight
  rw [prod_div_distrib, Fintype.prod_sum (κ:=fun _ : I => K) p,Fintype.card_fun]
  simp

theorem marginal (p : Weights I K) (i : I) (f : K → ℝ) :
    avg (fun k => weight p k * f (k i)) =
     (∏ j ∈ univ.erase i, avg (p j)) * avg (fun t => p i t * f t) := by
  simp_rw [← applyMark,split]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · exact prod_congr rfl (by
      intro j hj
      apply avg_ext
      intro t
      simp [mark,(mem_erase.mp hj).1])
  · apply avg_ext
    intro t
    simp [mark]

theorem separate (p : Weights I K) (a : Weights I K) :
    avg (fun k => weight p k * weight a k) =
    ∏ i, avg (fun t => p i t * a i t) := by
  simp only [weight,← prod_mul_distrib]
  exact split (fun i t => p i t * a i t)

variable [Fintype X]
theorem independentBank (p : Weights I K) (f : (I → K) → ℝ) (g : X → ℝ) :
    avg (fun k => avg (fun x => weight p k * f k * g x)) =
    avg (fun k => weight p k * f k) * avg g := by
  simp_rw [mul_avg,avg_mul]

theorem firstGuess {p : Weights I K} (hp : valid p) (i : I) (c : K) :
    avg (fun k => weight p k * (if k i = c then (1:ℝ) else 0)) ≤
      1/(Fintype.card K : ℝ) := by
  haveI : Nonempty K := ⟨c⟩
  apply le_trans (b:=avg (fun k : I → K => unitW i c * (if k i = c then (1:ℝ) else 0)))
  · exact avg_mono fun k => mul_le_mul_of_nonneg_right (weightOK hp k).2
      (by split <;> norm_num)
  have e := marginal (unitW : Weights I K) i (fun t => if t = c then (1:ℝ) else 0)
  simp only [unitWeight,unitW,one_mul,avg_const,prod_const_one] at e
  simpa [unitW,avg] using e.le

end PSI.Window42
