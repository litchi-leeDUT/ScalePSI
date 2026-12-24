import Prior41

noncomputable section
namespace PSI.Reduction41
open Cut39
open scoped Classical

variable {K V B A D : Type} [Field K] [Fintype K]
  [Fintype V] [AddCommGroup V] [Module K V] [DecidableEq B] [Fintype B]

def allow (F d : V → B) (k : K) (y : V × V) := one (F (y.2+k • y.1)) (d y.1)
def ratio (F d : V → B) (y : V × V) := prob F (d y.1)

omit [Fintype B] [Fintype K] [Fintype V] in
lemma okA (F d : V → B) (k : K) : Safe (allow F d k) := by
  intro y
  unfold allow one
  split <;> simp [UnitScore]

omit [Fintype B] in
lemma okR (F d : V → B) : Safe (ratio F d) := by
  intro y
  apply Sim.unit_avg
  intro x
  unfold one
  split <;> simp [UnitScore]

omit [Fintype B] [Fintype K] in
lemma sameMass (F d : V → B) (k : K) : avg (allow F d k) = avg (ratio F d) := by
  rw [splitPair,splitPair]
  apply avg_ext
  intro u
  change avg (fun x => one (F (x + k • u)) (d u)) = avg (fun _ : V => prob F (d u))
  rw [avg_const]
  exact shift_mean (fun x => one (F x) (d u)) (k • u)

omit [Fintype B] [Fintype K] in
lemma rejected (F d : V → B) (stop : K → V × V → A) (k : K) :
    Measure _ (rej (allow F d k) (stop k)) (1-avg (ratio F d)) := by
  rw [← sameMass F d k]
  exact measureRej _ (okA F d k) _

def main (F d : V → B) (stop : K → V × V → A) (n : V × V → Sem D K A) :
    Family D K A := fun k => {
  real := fun l w j f => rej (allow F d k) (stop k) f +
      avg (fun y => allow F d k y * (n y).real l w j f)
  core := fun f => rej (allow F d k) (stop k) f +
      avg (fun y => ratio F d y * (n y).core f)
  realUnit := fun l w j f hf => survival _ _ _ (okA F d k)
    (fun y => (n y).realUnit l w j f hf) (rej_bound _ (okA F d k) _ f hf)
  coreUnit := by
    intro f hf
    apply survival _ _ _ (okR F d) (fun y => (n y).coreUnit f hf)
    rw [← sameMass F d k]
    exact rej_bound _ (okA F d k) _ f hf }

omit [Fintype B] [Fintype K] in
theorem mainLaw (F d : V → B) (stop : K → V × V → A) (n : V × V → Sem D K A)
    (law : ∀ y, Measure _ (n y).core 1) (k : K) : Measure _ (main F d stop n k).core 1 := by
  have t := Measure.mean (A:=A) (fun y f => ratio F d y * (n y).core f)
    (fun y => ratio F d y * 1) (fun y => .scale _ (okR F d y).1 (law y))
  simp only [mul_one] at t
  have m := Measure.add (rejected F d stop k) t
  rw [sub_add_cancel] at m
  exact m

theorem mainSound (hc : Fintype.card K = 2^128) (F d : V → B)
    (stop : K → V × V → A) (n : V × V → Sem D K A) {ε : ℝ}
    (law : ∀ y, Measure _ (n y).core 1) (h : ∀ y, Cut39.Valid false ε (n y)) :
    Sound (toll + ε) (main F d stop n) := by
  refine ⟨mainLaw F d stop n law,?_⟩
  intro l f hf p hp
  let r := fun w y => (n y).core (f w)
  let residual := fun w k y => p w k * allow F d k y *
    ((n y).real l w k (f w) - (n y).core (f w))
  let localGap := fun w k => p w k *
    (avg (fun y => allow F d k y * r w y) - avg (fun y => ratio F d y * r w y))
  have hl (w : K) : |avg (localGap w)| ≤ toll := by
    let L := oldShift hc (p w) (hp w) F d stop
    have z := L.score w (r w) (fun y => (n y).coreUnit _ (hf w))
    unfold localGap
    simp only [mul_sub,avg_sub,avg_mul]
    unfold L at z
    simp only [oldShift,prior,mul_assoc] at z
    simp only [allow,ratio,mul_assoc,← mul_avg]
    exact z
  have hr (y : V × V) : |avg (fun w => avg (fun k => residual w k y))| ≤ ε := by
    apply h y l f hf (fun w k => p w k * allow F d k y)
    refine ⟨fun w k => ?_,by simp⟩
    rw [abs_of_nonneg (mul_nonneg (hp w k).1 (okA F d k y).1)]
    exact mul_le_one₀ (hp w k).2 (okA F d k y).1 (okA F d k y).2
  have eqn (w k : K) :
      p w k * ((main F d stop n k).real l w k (f w) - (main F d stop n k).core (f w)) =
      localGap w k + avg (residual w k) := by
    unfold residual localGap r
    simp only [main,mul_assoc,mul_sub,avg_sub,mul_avg]
    ring
  simp_rw [eqn,avg_add]
  rw [avg3 residual]
  exact (abs_add_le _ _).trans (add_le_add
    ((avg_abs_le _).trans ((avg_mono hl).trans (le_of_eq (avg_const _))))
    ((avg_abs_le _).trans ((avg_mono hr).trans (le_of_eq (avg_const _)))))

end PSI.Reduction41
