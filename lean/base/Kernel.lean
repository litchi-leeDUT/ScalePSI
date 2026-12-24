import Columns
import Compose

/-! Observers invariant along the kernel; output tests may also be projected. -/
noncomputable section
namespace PSI
open scoped Classical
variable {A Y T W : Type} [AddCommGroup A] [Fintype A]
  [AddCommGroup Y] [DecidableEq Y] [AddCommGroup T] [Fintype T]
  [AddCommGroup W] [DecidableEq W]

def cov (i z : A → ℝ) := avg (fun x => i x * z x) - avg i * avg z

omit [AddCommGroup A] in
lemma cov_enlarge (a b z : A → ℝ) (hle : ∀ x, a x ≤ b x)
    (hz : ∀ x, z x ∈ Set.Icc (0:ℝ) 1) :
    |cov b z| ≤ |cov a z| + (avg b - avg a) := by
  have h1 := avg_mono (fun x => mul_le_mul_of_nonneg_right (hle x) (hz x).1)
  have h2 : avg (fun x => b x * z x) - avg (fun x => a x * z x) ≤ avg b - avg a := by
    rw [← avg_sub,← avg_sub]
    apply avg_mono
    intro x
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hle x)) (hz x).2
  have h3 := mul_nonneg (sub_nonneg.mpr (avg_mono hle)) (avg_nonneg (fun x => (hz x).1))
  have h4 := mul_le_of_le_one_right (sub_nonneg.mpr (avg_mono hle))
    (show avg z ≤ 1 from by
      by_cases he : Nonempty A
      · exact (avg_mono (fun x => (hz x).2)).trans (le_of_eq (avg_const _))
      · have : IsEmpty A := not_nonempty_iff.mp he
        simp [avg])
  unfold cov
  rw [abs_le]
  constructor
  · linarith [neg_le_abs (avg (fun x => a x * z x) - avg a * avg z)]
  · linarith [le_abs_self (avg (fun x => a x * z x) - avg a * avg z)]

lemma cov_translate (i z : A → ℝ) (g : T →+ A)
    (hz : ∀ x t, z (x+g t) = z x) :
    cov i z = cov (fun x => avg (fun t => i (x+g t))) z := by
  have h (f : A → ℝ) : avg (fun x => avg (fun t => f (x+g t))) = avg f := by
    rw [avg_swap (fun x t => f (x+g t))]
    simp_rw [shift_mean, avg_const]
  unfold cov
  rw [h i]
  have hi := h (fun x => i x * z x)
  simp_rw [hz,avg_mul] at hi
  rw [hi]

lemma cov_affine (f : A →+ Y) (g : T →+ A) (z : A → ℝ) (y : Y)
    (hz : ∀ x, z x ∈ Set.Icc (0:ℝ) 1) (hide : ∀ x t, z (x+g t) = z x) :
    |cov (fun x => one (f x) y) z| ≤ (zeroFreq (f.comp g) - zeroFreq f)/2 := by
  rw [cov_translate _ _ g hide]
  let p := fun x => prob (fun t => f (x+g t)) y
  change |cov p z| ≤ _
  unfold cov
  rw [← mul_avg (avg p) z]
  refine (centered_bound p z hz).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  have hp : avg p = prob (fun x => f x) y := coset_avg _ _ _
  rw [hp]
  exact (avg_mono (fun x => affine_point f g x y)).trans (le_of_eq (avg_const _))

lemma kernel_growth (f : A →+ Y) (P : Y →+ W) :
    zeroFreq f ≤ zeroFreq (P.comp f) := by
  apply avg_mono
  intro x
  by_cases h : f x = 0
  · simp [one,h]
  · simp only [one,if_neg h]
    split <;> norm_num

lemma projected_cov (f : A →+ Y) (P : Y →+ W) (g : T →+ A)
    (z : A → ℝ) (d : W) (hz : ∀ x, z x ∈ Set.Icc (0:ℝ) 1)
    (hide : ∀ x t, z (x+g t) = z x) :
    |cov (fun x => one ((P.comp f) x) d) z| ≤
    (zeroFreq (f.comp g)-zeroFreq f)/2 + (zeroFreq (P.comp f)-zeroFreq f) := by
  by_cases h : ∃ x, (P.comp f) x = d
  · obtain ⟨a,ha⟩ := h
    have hle (x : A) : one (f x) (f a) ≤ one ((P.comp f) x) d := by
      by_cases he : f x = f a
      · simp [one,←ha,he]
      · simp only [one,if_neg he]
        split <;> norm_num
    have he := cov_enlarge _ _ z hle hz
    rw [show avg (fun x => one ((P.comp f) x) d) = _ from coset_freq _ _ a ha,
        show avg (fun x => one (f x) (f a)) = _ from coset_freq f _ a rfl] at he
    exact he.trans (add_le_add (cov_affine f g z _ hz hide) le_rfl)
  · push_neg at h
    have hh (x : A) : one ((P.comp f) x) d = 0 := if_neg (h x)
    simp only [cov,hh,zero_mul,avg_const,sub_self,abs_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr (kernel_le f g)) (by norm_num))
      (sub_nonneg.mpr (kernel_growth f P))

variable {D : Type} [Fintype D] [Nonempty D]

omit [Nonempty D] in
lemma mix_zero (f : A →+ Y) (g : D → T →+ A) (δ : ℝ)
    (h : Mix (fun w : D × T => g w.1 w.2) δ) :
    avg (fun u => zeroFreq (f.comp (g u))) ≤ zeroFreq f + (1-zeroFreq f)*δ := by
  have hs : SubTest (fun x => f x = 0) := by
    constructor
    · exact map_zero _
    · intro x y hx hy
      simp [hx,hy]
  have hb := h _ hs
  rw [avg_prod (fun u t => hit (fun x => f x = 0) (g u t))] at hb
  have h1 (x : A) : hit (fun x => f x = 0) x = one (f x) 0 := by
    by_cases hx : f x = 0 <;> simp [hit,one,hx]
  have h2 : density (fun x => f x = 0) = zeroFreq f := by
    unfold density zeroFreq prob
    exact congrArg avg (funext h1)
  simp only [h2,h1] at hb
  exact hb

lemma projected_mass (f : A →+ Y) (P : D → Y →+ W) (ε : ℝ)
    (he : 0 ≤ ε) (coll : ∀ y, y ≠ 0 → avg (fun u => one (P u y) 0) ≤ ε) :
    avg (fun u => zeroFreq ((P u).comp f)) ≤ zeroFreq f + ε := by
  change avg (fun u => avg (fun x => one (P u (f x)) 0)) ≤ _
  rw [avg_swap (fun u x => one (P u (f x)) 0)]
  have hl (x : A) : avg (fun u => one (P u (f x)) 0) ≤ one (f x) 0 + ε := by
    by_cases hx : f x = 0
    · simp only [hx,map_zero,avg_const,one,if_true]; exact le_add_of_nonneg_right he
    · simpa only [one,if_neg hx,zero_add] using coll _ hx
  refine (avg_mono hl).trans ?_
  rw [avg_add,avg_const]; exact le_rfl

theorem projected_test (f : A →+ Y) (P : D → Y →+ W) (g : D → T →+ A)
    (δ ε : ℝ) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (mix : Mix (fun w : D × T => g w.1 w.2) δ)
    (coll : ∀ y, y ≠ 0 → avg (fun u => one (P u y) 0) ≤ ε)
    (target : D → W) (z : D → A → ℝ) (hz : ∀ u x, z u x ∈ Set.Icc (0:ℝ) 1)
    (hide : ∀ u x t, z u (x+g u t) = z u x) :
    |avg (fun u => cov (fun x => one (P u (f x)) (target u)) (z u))| ≤ δ/2 + ε := by
  refine (avg_abs_le _).trans ((avg_mono (fun u =>
    projected_cov f (P u) (g u) (z u) (target u) (hz u) (hide u))).trans ?_)
  simp only [div_eq_mul_one_div (zeroFreq _ - _) (2:ℝ),avg_add,avg_mul,avg_sub,avg_const]
  nlinarith [mix_zero f g δ mix,projected_mass f P ε he coll,zero_freq_pos f]
end PSI
