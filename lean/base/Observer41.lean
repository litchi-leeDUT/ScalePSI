import Both41

noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical
variable {Q R S T : Type}

def chain (g : S → Sim.Query Q R T) : Sim.Query Q R S → Sim.Query Q R T
  | .done s => g s
  | .ask q f => .ask q (fun a => chain g (f a))

theorem chainEval (p : Sim.Query Q R S) (g : S → Sim.Query Q R T) (t : Q → R) :
    Sim.evaluate t (chain g p) = Sim.evaluate t (g (Sim.evaluate t p)) := by
  induction p with
  | done => rfl
  | ask a f ih => exact ih _

variable {D K P X Id J : Type} [Field K] [Fintype K] [AddCommGroup X] [Fintype X]
abbrev TView (S P Id J R : Type) := Result S P (Addr Id J) R

structure Private (S P K Id J R : Type) where
  ref : K → TView S P Id J R → Reference Id J
  table : K → TView S P Id J R → (Id → Word) → Addr Id J → R

def put (a : Private S P K Id J R) (x : Id → Word) (w : K)
    (z : TView S P Id J R) : TView S P Id J R :=
  (z.1,patch (a.ref w z) z.2 (a.table w z) x)

def observer (b : Suffix S P K X Q R) (total : D → K → P → X)
    (d : D) (v : K) (u : X) : Bare S P → Sim.Query Q R ℝ
  | .halt s => b.stopped s
  | .ready p =>
    chain (fun z => b.after z.1 z.2 (if release z.1 then some (v,total d v p-u) else none))
      (b.interact (b.trace p) (u-b.raw p))

omit [Field K] [Fintype K] [Fintype X] in
theorem observerOK (b : Suffix S P K X Q R) (total : D → K → P → X)
    (d : D) (v : K) (u : X) (s : Bare S P) (t : Q → R) :
    UnitScore (Sim.evaluate t (observer b total d v u s)) := by
  cases s with
  | halt => exact b.goodStop _ _
  | ready =>
    rw [observer,chainEval]
    exact b.goodAfter _ _ _ _

omit [Field K] [Fintype K] in
theorem payMean (b : Suffix S P K X Q R) (total : D → K → P → X)
    (d : D) (v : K) (z : Result S P Q R) :
    pay b total d v z = avg (fun u => Sim.evaluate z.2 (observer b total d v u z.1)) := by
  rcases z with ⟨s,t⟩
  cases s with
  | halt => simp [pay,observer]
  | ready => simp only [pay,observer,chainEval,last]

variable [Fintype Id]
def Limit (b : Suffix S P K X (Addr Id J) R) (total : D → K → P → X) (d : D) (n : ℕ) :=
  ∀ v u s t, (Sim.logOf t (observer b total d v u s)).length ≤ n

omit [Field K] [Fintype K] in
theorem limitGap (a : Private S P K Id J R) (b : Suffix S P K X (Addr Id J) R)
    (total : D → K → P → X) (d : D) (n : ℕ) (limit : Limit b total d n)
    (v w : K) (z : TView S P Id J R) :
    |avg (fun x => pay b total d v (put a x w z)) - pay b total d v z| ≤ n/(2:ℝ)^128 := by
  simp_rw [payMean]
  rw [avg_swap]
  apply Sim.avg_gap
  intro u
  have h := pageGap (observer b total d v u z.1) z.2 (a.ref w z) (a.table w z)
    (observerOK b total d v u z.1) (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    n (limit _ _ _ _)
  simp only [one_mul,avg_sub,avg_const] at h
  exact h

def wired (a : Private S P K Id J R) (g : Family D K (TView S P Id J R))
    (input : D) (f : K → TView S P Id J R → ℝ) :=
  avg (fun x => value g input (fun w z => f w (put a x w z)))

/-- Virtual keys and the comparator's key are deliberately separate. -/
theorem wiredGap {ε : ℝ} (a : Private S P K Id J R) (b : Suffix S P K X (Addr Id J) R)
    (g : Family D K (TView S P Id J R)) (hg : Sound ε g)
    (total : D → K → P → X) (d input : D) (v : K → K) (n : ℕ) (limit : Limit b total d n) :
    |wired a g input (fun w => pay b total d (v w)) -
      common g (fun w => pay b total d (v w))| ≤ ε + n/(2:ℝ)^128 := by
  let F := fun (x : Id → Word) w z => pay b total d (v w) (put a x w z)
  have l : |wired a g input (fun w => pay b total d (v w)) -
      avg (fun x => common g (F x))| ≤ ε :=
    Sim.avg_gap _ _ _ (fun x => collapse hg input (F x)
      (fun w z => boundedPay b total d _ _))
  have r : |avg (fun x => common g (F x)) -
      common g (fun w => pay b total d (v w))| ≤ n/(2:ℝ)^128 := by
    unfold common
    rw [avg_swap (fun x w => avg (fun k => (g k).core (F x w)))]
    apply Sim.avg_gap
    intro w
    rw [mix (lawAtRoot hg) (fun x => F x w)]
    exact (measureGap (lawAtRoot hg) _ _ _ (limitGap a b total d n limit (v w) w)).trans
      (by rw [one_mul])
  exact (abs_sub_le _ _ _).trans (add_le_add l r)

theorem delivery {ε : ℝ} (a : Private S P K Id J R) (b : Suffix S P K X (Addr Id J) R)
    (g : Family D K (TView S P Id J R)) (hg : Sound ε g)
    (total honest : D → K → P → X) (d dummy : D) (n : ℕ) (limit : Limit b total d n)
    (link : ∀ e w p, honest e w p + b.raw p = total e w p) :
    |wired a g d (realPay b honest d) -
      avg (fun v => wired a g dummy (simPay b total honest d dummy v))| ≤
      2*(ε + n/(2:ℝ)^128) := by
  have e1 : realPay b honest d = pay b total d := funext (freshReal b total honest link d)
  have e2 (v : K) : simPay b total honest d dummy v = fun _ => pay b total d v :=
    funext (virtual b total honest link d dummy v)
  simp_rw [e1,e2]
  have l := wiredGap a b g hg total d d id n limit
  have r := Sim.avg_gap (fun v => wired a g dummy (fun _ => pay b total d v))
    (fun v => common g (fun _ => pay b total d v)) _
    (fun v => wiredGap a b g hg total d dummy (fun _ => v) n limit)
  have stable : avg (fun v => common g (fun _ => pay b total d v)) =
      common g (pay b total d) := by simp only [common,avg_const]
  rw [stable,abs_sub_comm] at r
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add l r)

end PSI.Reduction41
