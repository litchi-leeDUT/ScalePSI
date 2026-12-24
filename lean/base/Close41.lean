import Main41

/- The terminal score uses the actual reference value only on live records.
   All aborts retain the observer's continuation and its table. -/
noncomputable section
namespace PSI.Reduction41
open Cut39
open scoped Classical

variable {K X S P Q R D : Type} [Field K] [Fintype K] [AddCommGroup X] [Fintype X]
  {ε : ℝ}

/-- Positions after the cut are A commit, B commit, A open, B open,
A confirmation and B confirmation. sent counts the accepted prefix. -/
inductive Stage where
  | atCut | commitA | commitB | openA | openB | confirmA | confirmB
  deriving DecidableEq, Repr

def release (j : Stage) : Bool := j == .confirmB

theorem gate (j : Stage) : release j = true ↔ j = .confirmB := by cases j <;> decide

/-- S includes the strategy's retained tape. The decision to abort sees
neither the functionality's U nor the honest output. -/
structure Suffix (S P K X Q R : Type) where
  trace : P → S
  raw : P → X
  stopped : S → Sim.Query Q R ℝ
  interact : S → X → Sim.Query Q R (Stage × S)
  after : Stage → S → Option (K × X) → Sim.Query Q R ℝ
  goodStop : ∀ s t, UnitScore (Sim.evaluate t (stopped s))
  goodAfter : ∀ j s o t, UnitScore (Sim.evaluate t (after j s o))

abbrev Pay (S P Q R : Type) := Result S P Q R → ℝ

def last (b : Suffix S P K X Q R) (p : P) (t : Q → R) (m : X) (w : K) (honest : X) :=
  let z := Sim.evaluate t (b.interact (b.trace p) m)
  Sim.evaluate t (b.after z.1 z.2 (if release z.1 then some (w,honest) else none))

def pay (b : Suffix S P K X Q R) (total : D → K → P → X) (d : D) (w : K) :
    Pay S P Q R
  | (.halt s,t) => Sim.evaluate t (b.stopped s)
  | (.ready p,t) => avg (fun u => last b p t (u-b.raw p) w (total d w p - u))

omit [Field K] [Fintype K] in
theorem boundedPay (b : Suffix S P K X Q R) (T : D → K → P → X) (d : D) (w : K) :
    Safe (pay b T d w) := by
  rintro ⟨s,t⟩
  cases s with
  | halt s => exact b.goodStop s t
  | ready p => exact Sim.unit_avg _ (fun u => b.goodAfter _ _ _ _)

def realPay (b : Suffix S P K X Q R) (H : D → K → P → X) (d : D) (w : K) :
    Pay S P Q R
  | (.halt s,t) => Sim.evaluate t (b.stopped s)
  | (.ready p,t) => avg (fun m => last b p t m w (H d w p - m))

/-- v is the ideal honest key, w belongs to the virtual execution.
The vector supplied by the ideal functionality is sampled only at .ready. -/
def simPay (b : Suffix S P K X Q R) (T H : D → K → P → X) (d dummy : D) (v w : K) :
    Pay S P Q R
  | (.halt s,t) => Sim.evaluate t (b.stopped s)
  | (.ready p,t) =>
    let c := T dummy w p - H dummy w p
    avg (fun u => last b p t (u-c) v (T d v p-u))

omit [Field K] [Fintype K] in
theorem freshReal (b : Suffix S P K X Q R) (T H : D → K → P → X)
    (link : ∀ d w p, H d w p + b.raw p = T d w p) (d : D) (w : K) :
    realPay b H d w = pay b T d w := by
  funext z
  rcases z with ⟨s,t⟩
  cases s with
  | halt => rfl
  | ready p =>
    simp only [realPay,pay]
    rw [← avg_equiv (Equiv.addRight (b.raw p))
      (fun u => last b p t (u-b.raw p) w (T d w p - u))]
    apply avg_ext
    intro m
    change last b p t m w (H d w p-m) =
      last b p t (m+b.raw p-b.raw p) w (T d w p-(m+b.raw p))
    rw [add_sub_cancel_right,← link,add_sub_add_right_eq_sub]

omit [Field K] [Fintype K] in
theorem virtual (b : Suffix S P K X Q R) (T H : D → K → P → X)
    (link : ∀ d w p, H d w p + b.raw p = T d w p) (d dummy : D) (v w : K) :
    simPay b T H d dummy v w = pay b T d v := by
  funext z
  rcases z with ⟨s,t⟩
  cases s with
  | halt => rfl
  | ready p =>
    simp only [simPay,pay,← link,add_sub_cancel_left]

variable {A : Type}

def value (g : Family D K A) (d : D) (f : K → A → ℝ) :=
  avg (fun w => avg (fun k => (g k).real d w k (f w)))

def common (g : Family D K A) (f : K → A → ℝ) :=
  avg (fun w => avg (fun k => (g k).core (f w)))

theorem lawAtRoot {g : Family D K A} (h : Sound ε g) :
    Measure A (fun f => avg (fun k => (g k).core f)) 1 := by
  simpa only [avg_const] using Measure.mean (fun k => (g k).core) (fun _ => 1) h.law

omit [Field K] in
theorem collapse {g : Family D K A} (h : Sound ε g) (d : D)
    (f : K → A → ℝ) (good : ∀ w, Safe (f w)) :
    |value g d f - common g f| ≤ ε := by
  have z := h.gap d f good (fun _ _ => 1) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  simpa only [one_mul,avg_sub,value,common] using z

theorem changeInput {g : Family D K A} (h : Sound ε g) (d dummy : D)
    (f : K → A → ℝ) (good : ∀ w, Safe (f w)) :
    |value g d f - avg (fun v => value g dummy (fun _ => f v))| ≤ 2 * ε := by
  have l := collapse h d f good
  have r := Sim.avg_gap (fun v => value g dummy (fun _ => f v))
    (fun v => common g (fun _ => f v)) ε (fun v => collapse h dummy _ (fun _ => good v))
  have swap : avg (fun v => common g (fun _ => f v)) = common g f := by
    simp only [common,avg_const]
  rw [swap,abs_sub_comm] at r
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add l r)

theorem toIdeal (g : Family D K (Result S P Q R)) (hg : Sound ε g)
    (b : Suffix S P K X Q R) (T H : D → K → P → X)
    (link : ∀ d w p, H d w p + b.raw p = T d w p) (d dummy : D) :
    |value g d (realPay b H d) -
      avg (fun v => value g dummy (simPay b T H d dummy v))| ≤ 2 * ε := by
  have eq1 : realPay b H d = pay b T d := funext (freshReal b T H link d)
  have eq2 (v : K) : simPay b T H d dummy v = fun _ => pay b T d v :=
    funext (virtual b T H link d dummy v)
  simp_rw [eq1,eq2]
  exact changeInput hg d dummy _ (boundedPay b T d)

end PSI.Reduction41
