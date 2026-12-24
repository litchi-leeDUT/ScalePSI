import Smoothing

/-! The additive case via uniform cosets, without choosing a basis or dual. -/
noncomputable section
namespace PSI
open Finset
variable {V Y T : Type} [AddCommGroup V] [Fintype V] [AddCommGroup Y] [DecidableEq Y]
  [AddCommGroup T] [Fintype T]

def zeroFreq (f : V →+ Y) := prob (fun x => f x) 0

lemma coset_freq (f : V →+ Y) (y : Y) (a : V) (h : f a = y) :
    prob (fun x => f x) y = zeroFreq f := by
  subst y
  have hi (x : V) : one (f (x+a)) (f a) = one (f x) 0 := by
    simp [one]
  unfold prob
  rw [← shift_mean (fun x => one (f x) (f a)) a]
  simp_rw [hi]
  rfl

lemma freq_zero (f : V →+ Y) (y : Y) (h : ¬ ∃ x, f x = y) :
    prob (fun x => f x) y = 0 := by
  push_neg at h
  simp [prob, one, h]

lemma coset_avg (f : V →+ Y) (g : T →+ V) (y : Y) :
    avg (fun x => prob (fun t => f (x+g t)) y) = prob (fun x => f x) y := by
  unfold prob
  rw [avg_swap (fun x t => one (f (x + g t)) y)]
  have hs (t : T) : avg (fun x => one (f (x+g t)) y) = avg (fun x => one (f x) y) :=
    shift_mean (fun x => one (f x) y) _
  simp_rw [hs,avg_const]

omit [Fintype V] in
lemma freq_image (f : V →+ Y) (g : T →+ V) (x : V) (y : Y) :
    prob (fun t => f (x+g t)) y =
      prob (fun t => (f.comp g) t) (y - f x) := by
  apply avg_ext
  intro t
  simp [one, eq_sub_iff_add_eq, add_comm]

omit [Fintype V] in
lemma coset_cases (f : V →+ Y) (g : T →+ V) (x : V) (y : Y) :
    prob (fun t => f (x+g t)) y = 0 ∨
    prob (fun t => f (x+g t)) y = zeroFreq (f.comp g) := by
  rw [freq_image]
  by_cases h : ∃ t, f.comp g t = y - f x
  · obtain ⟨t,ht⟩ := h
    exact Or.inr (coset_freq _ _ t ht)
  · exact Or.inl (freq_zero _ _ h)

lemma zero_freq_pos (f : V →+ Y) : 0 ≤ zeroFreq f := by
  apply avg_nonneg
  intro x
  unfold one
  split <;> norm_num

lemma kernel_le (f : V →+ Y) (g : T →+ V) :
    zeroFreq f ≤ zeroFreq (f.comp g) := by
  unfold zeroFreq
  rw [← coset_avg f g 0, ← avg_const (A:=V) (prob (fun x => f.comp g x) 0)]
  apply avg_mono
  intro x
  rcases coset_cases f g x 0 with h | h
  · rw [h]; exact zero_freq_pos _
  · exact le_of_eq h

lemma kernel_gap (f : V →+ Y) (g : T →+ V) (a : V)
    (ha : ¬ ∃ t, f.comp g t = f a) :
    2 * zeroFreq f ≤ zeroFreq (f.comp g) := by
  let h := fun x => prob (fun t => f (x+g t)) 0
  have hs : avg (fun x => h x + h (x+a)) = 2 * zeroFreq f := by
    rw [avg_add, shift_mean, ← two_mul]
    exact congrArg (2 * ·) (coset_avg f g 0)
  rw [← hs, ← avg_const (A:=V) (zeroFreq (f.comp g))]
  apply avg_mono
  intro x
  have small (z : V) : h z ≤ zeroFreq (f.comp g) := by
    rcases coset_cases f g z 0 with e|e
    · exact le_trans (le_of_eq e) (zero_freq_pos _)
    · exact le_of_eq e
  by_cases hx : ∃ t, f.comp g t = 0 - f x
  · have hn : ¬ ∃ t, f.comp g t = 0 - f (x+a) := by
      rintro ⟨s,hs'⟩
      obtain ⟨t,ht⟩ := hx
      apply ha
      refine ⟨t-s,?_⟩
      rw [map_sub,ht,hs',map_add]; abel
    have h0 : h (x+a) = 0 := by rw [show h (x+a) = _ from freq_image f g (x+a) 0, freq_zero _ _ hn]
    rw [h0,add_zero]
    exact small x
  · have h0 : h x = 0 := by rw [show h x = _ from freq_image f g x 0, freq_zero _ _ hx]
    rw [h0,zero_add]
    exact small _

lemma affine_point (f : V →+ Y) (g : T →+ V) (x : V) (y : Y) :
    |prob (fun t => f (x+g t)) y - prob (fun x => f x) y| ≤
    zeroFreq (f.comp g) - zeroFreq f := by
  have le := kernel_le f g
  by_cases hy : ∃ a, f a = y
  · obtain ⟨a,ha⟩ := hy
    rw [coset_freq _ y a ha, freq_image]
    by_cases hx : ∃ t, f.comp g t = y - f x
    · obtain ⟨t,ht⟩ := hx
      rw [coset_freq _ _ t ht,abs_of_nonneg (sub_nonneg.mpr le)]
    · rw [freq_zero _ _ hx,zero_sub,abs_neg,abs_of_nonneg (zero_freq_pos f)]
      have hn : ¬ ∃ t, f.comp g t = f (a-x) := by rwa [map_sub,ha]
      linarith [kernel_gap f g (a-x) hn]
  · have h0 : prob (fun t => f (x+g t)) y = 0 := by
      unfold prob
      have hh (t : T) : f (x+g t) ≠ y := fun e => hy ⟨_,e⟩
      simp only [one,if_neg (hh _), avg_const]
    rw [h0, freq_zero _ _ hy,sub_self,abs_zero]
    exact sub_nonneg.mpr le

variable {K : Type} [Field K] [Fintype K] [Module K V]

def direction (K : Type) [Field K] [Module K V] (u : V) : K →+ V :=
  ⟨⟨fun t => t • u, zero_smul K u⟩,fun a b => add_smul a b u⟩

lemma kernel_avg (f : V →+ Y) :
    avg (fun u => zeroFreq (f.comp (direction K u))) =
    (1 - zeroFreq f) / Fintype.card K + zeroFreq f := by
  classical
  change avg (fun u => avg (fun t : K => one (f (t • u)) 0)) = _
  rw [avg_swap (fun u (t : K) => one (f (t • u)) 0)]
  have hs (t : K) : avg (fun u => one (f (t • u)) 0) =
      (if (0:K) = t then 1 - zeroFreq f else 0) + zeroFreq f := by
    by_cases h : t = 0
    · subst t
      simp [one]
    · rw [if_neg (Ne.symm h), zero_add]
      let e : V ≃ V := ⟨fun u => t • u, fun u => t⁻¹ • u,
        fun u => inv_smul_smul₀ h u, fun u => smul_inv_smul₀ h u⟩
      exact avg_equiv e (fun x : V => one (f x) 0)
  simp_rw [hs]
  rw [avg_add,avg_same,avg_const]

theorem affine_filter (f : V →+ Y) (target : V → Y) :
    shiftTV K (fun x => f x) target ≤ 1 / (2 * (Fintype.card K : ℝ)) := by
  unfold shiftTV
  rw [mul_comm (2:ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ avg (fun u => zeroFreq (f.comp (direction K u)) - zeroFreq f) := by
      apply avg_mono
      intro u
      rw [← avg_const (A:=V) (zeroFreq _ - zeroFreq _)]
      exact avg_mono (fun x => affine_point f (direction K u) x (target u))
    _ ≤ _ := by
      rw [avg_sub,avg_const,kernel_avg,add_sub_cancel_right]
      exact div_le_div_of_nonneg_right (sub_le_self _ (zero_freq_pos f)) (by positivity)
end PSI
