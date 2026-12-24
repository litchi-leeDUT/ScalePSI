import Key40

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical

variable {D K I L S R P Id : Type} [Field K] [Fintype K] [AddCommGroup L]

def replace (run : Observer S I L K Id P R) (v : K) : Observer S I L K Id P R :=
  fun z => run (ScalePSI38.rekey z v)

omit [Field K] [Fintype K] [AddCommGroup L] in
theorem stopped (run : Observer S I L K Id P R) (v : K) (s : S) :
    replace run v (.stopped s) = run (.stopped s) := rfl

omit [Field K] [Fintype K] [AddCommGroup L] in
theorem rekeyView (w v : K) (z : Bare S (Snap S I L K)) :
    ScalePSI38.rekey (disclose w z) v = disclose v z := by cases z <;> rfl

theorem referenceSwap (hc : Fintype.card K = 2^128) (b : Start D K I L S Id P R)
    (run : Observer S I L K Id P R) :
    avg (fun v => commonAt hc b (replace run v)) = commonAt hc b run := by
  have swap (v w : K) : post (replace run v) w = post run v := by
    funext t
    simp only [post,replace,rekeyView]
  unfold commonAt scoreCore
  simp only [swap,avg_const]

variable [Fintype Id] {N : Type} {U : N → Type} {V : Option Id → Type}
  [Fintype N] [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

def rawScore (hc : Fintype.card K = 2^128) (codec : Word ≃ K)
    (ds : N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Tape U V → Tape U V → Row U → Start D K I L S Id P R)
    (d : D) (run : Observer S I L K Id P R) : ℝ :=
  let e := both ds ur vs wr
  avg (fun r => avg (fun x : Hidden U V =>
    actualAt hc codec (start r (e r) (x.1+r.1.1)) run d (x.2+r.1.2)))

lemma swapThree {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    avg (fun a => avg (fun b => avg (f a b))) =
      avg (fun b => avg (fun c => avg (fun a => f a b c))) := by
  rw [avg_swap (fun a b => avg (f a b))]
  exact avg_ext (fun b => avg_swap (fun a c => f a b c))

/-- Same start function, dummy input and independent comparison key.
The hidden virtual word is still used for the virtual private pages. -/
theorem registeredTransfer (hc : Fintype.card K = 2^128) (codec : Word ≃ K)
    (ds : N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Tape U V → Tape U V → Row U → Start D K I L S Id P R)
    (run : Observer S I L K Id P R) (d dummy : D)
    (h : ∀ z t, UnitScore (Sim.evaluate t (run z)))
    (n : ℕ) (limit : ∀ w (v : View S I L K Id P R),
      (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    let F := rawScore hc codec ds ur vs wr start
    |F d run - avg (fun v => F dummy (replace run v))| ≤
        2*(prefixPrice K + n / (2:ℝ)^128) := by
  intro F
  let e := both ds ur vs wr
  let ref := fun t => avg (fun z => avg (fun y => commonAt hc (start (e.symm z) z y) t))
  have first : |F d run - ref run| ≤ prefixPrice K + n / (2:ℝ)^128 :=
    registeredJoint hc codec ds ur vs wr start run d h n limit
  have last : |avg (fun v => F dummy (replace run v)) - avg (fun v => ref (replace run v))| ≤
      prefixPrice K + n / (2:ℝ)^128 := by
    apply Sim.avg_gap
    intro v
    apply registeredJoint hc codec ds ur vs wr start (replace run v) dummy
      (fun z t => h _ t) n
    intro w t
    simp only [replace,rekeyView]
    exact limit v t
  have stable : avg (fun v => ref (replace run v)) = ref run := by
    unfold ref
    rw [swapThree (fun v z y => commonAt hc (start (e.symm z) z y) (replace run v))]
    simp only [referenceSwap]
  rw [stable,abs_sub_comm] at last
  rw [two_mul]
  exact (abs_sub_le _ (ref run) _).trans (add_le_add first last)

omit [Field K] in
theorem price (hc : Fintype.card K = 2^128) (n : ℕ) (hn : n ≤ 2^40) :
    prefixPrice K + n / (2:ℝ)^128 < 462 / (10:ℝ)^21 := by
  apply lt_of_le_of_lt (add_le_add le_rfl
    (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn) (by positivity : 0 ≤ (2:ℝ)^128)))
  norm_num [prefixPrice,fee,toll,hc]

end PSI.Refine40
