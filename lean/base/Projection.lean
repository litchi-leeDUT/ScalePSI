import Affine
noncomputable section
namespace PSI
open Finset
open scoped Classical
variable {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

def hit (P : A → Prop) (x : A) : ℝ := if P x then 1 else 0
def density (P : A → Prop) := avg (hit P)

structure SubTest (P : A → Prop) : Prop where
  zero : P 0
  sub : ∀ {x y}, P x → P y → P (x-y)

def section0 (P : A × B → Prop) (x : A) := P (x,0)
def project (P : A × B → Prop) (y : B) := ∃ x, P (x,y)

variable {P : A × B → Prop}

omit [Fintype A] [Fintype B] in
lemma sub0 (h : SubTest P) : SubTest (section0 P) where
  zero := h.zero
  sub := by
    intro x y hx hy
    have h' := h.sub (x:=(x,0)) (y:=(y,0)) hx hy
    change P (x-y,0-0) at h'
    simpa only [sub_zero] using h'

omit [Fintype A] [Fintype B] in
lemma subProject (h : SubTest P) : SubTest (project P) where
  zero := ⟨0,h.zero⟩
  sub := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u-v,h.sub hu hv⟩

omit [Fintype A] [Fintype B] in
lemma translate (h : SubTest P) (x a : A) (y : B) (ha : P (a,y)) :
    P (x+a,y) ↔ section0 P x := by
  constructor
  · intro hx
    have h' := h.sub hx ha
    change P (x+a-a,y-y) at h'
    simpa only [add_sub_cancel_right,sub_self] using h'
  · intro hx
    have hm := h.sub h.zero ha
    have h' := h.sub (x:=(x,0)) (y:=0-(a,y)) hx hm
    rw [zero_sub,sub_neg_eq_add] at h'
    change P (x+a,0+y) at h'
    rwa [zero_add] at h'

omit [Fintype B] in
lemma slice (h : SubTest P) (y : B) :
    avg (fun x => hit P (x,y)) = density (section0 P) * hit (project P) y := by
  by_cases hy : project P y
  · rw [show hit (project P) y = 1 from if_pos hy, mul_one]
    obtain ⟨a,ha⟩ := hy
    rw [← shift_mean (fun x => hit P (x,y)) a]
    unfold density
    apply avg_ext
    intro x
    simp only [hit,translate h x a y ha]
  · have hn (x : A) : ¬ P (x,y) := fun hx => hy ⟨x,hx⟩
    simp only [hit, if_neg hy, if_neg (hn _), mul_zero, avg_const]

lemma split_density (h : SubTest P) :
    density P = density (section0 P) * density (project P) := by
  rw [show density P = avg (fun x => avg (fun y => hit P (x,y))) from
    avg_prod (fun x y => hit P (x,y)), avg_swap (fun x y => hit P (x,y))]
  simp_rw [slice h, mul_avg]
  rfl

omit [AddCommGroup A] [Fintype A] in
lemma hit_ge (T : A → Prop) (x : A) : 0 ≤ hit T x := by unfold hit; split <;> norm_num
omit [AddCommGroup A] [Fintype A] in
lemma hit_le (T : A → Prop) (x : A) : hit T x ≤ 1 := by unfold hit; split <;> norm_num

omit [AddCommGroup A] in
lemma density_ge (T : A → Prop) : 0 ≤ density T := avg_nonneg (hit_ge T)
omit [AddCommGroup A] in
lemma density_le [Nonempty A] (T : A → Prop) : density T ≤ 1 :=
  (avg_mono (hit_le T)).trans (le_of_eq (avg_const 1))

/-- An upper bound on the probability that a random kernel vector passes a subgroup test. -/
def Mix {R : Type} [Fintype R] (g : R → A) (δ : ℝ) : Prop :=
  ∀ T : A → Prop, SubTest T →
     avg (fun r => hit T (g r)) ≤ density T + (1 - density T) * δ


end PSI
