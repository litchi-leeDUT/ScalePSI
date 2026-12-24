import Execute40

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical

theorem mix {A X : Type} [Fintype X] {e : (A → ℝ) → ℝ} {m : ℝ}
    (h : Measure A e m) (f : X → A → ℝ) :
    avg (fun x => e (f x)) = e (fun a => avg (fun x => f x a)) := by
  induction h with
  | atom => rfl
  | scale _ _ _ ih => rw [mul_avg,ih]
  | add _ _ ihu ihv => rw [avg_add,ihu,ihv]
  | mean e _ _ ih =>
    rw [avg_swap (fun x y => e y (f x))]
    exact avg_ext ih

/- The preprocessing interface is retained; the onlineFlight interface
is eliminated. Only record-indexed packet constructors are exposed. -/
structure Program (D K I L S Q R : Type) [Field K] where
  ordinary : Ordinary D K I L S Q R
  pairs : ℕ → Block K S Q R
  old : Shift K S Q R
  output : Shift K S Q R
  bank : S → Bank S I K L Q R
  packets : (s : S) → Script D K S I L Q R (bank s).corruptA

variable {D K I L S Q R Id P : Type} [Field K] [Fintype K] [AddCommGroup L]

def model (b : Program D K I L S Q R) : Backend D K I L S Q R :=
  ⟨b.ordinary,b.pairs,b.old,b.output,b.bank,fun s => flights (b.packets s)⟩

def onWire (b : Program D K I L S Q R) : Tail D K I L S Q R :=
  fun s => {
    real := fun d w k f => physical (b.bank s) (b.packets s) d w k f online ⟨s,0,0⟩
    core := (suffix (model b) s).core
    realUnit := by
      intro d w k f hf
      rw [refines]
      exact (suffix (model b) s).realUnit d w k f hf
    coreUnit := (suffix (model b) s).coreUnit }

theorem sameTail (b : Program D K I L S Q R) : onWire b = suffix (model b) := by
  funext s
  unfold onWire
  simp only [refines]
  rfl

abbrev Side (K S Q R : Type) [Field K] [Fintype K] := Shift K S Q R ⊕ Project K S Q R

def runPrefix (hc : Fintype.card K = 2^128) (b : Program D K I L S Q R)
    (side : Side K S Q R) : Tail D K I L S Q R :=
  Sum.elim
    (fun left =>
      (together (weave hc (model b).ordinary (nodeAt hc (model b)) 14285 (pairMarks ++ auxMarks) 83822)
        (together (mainA hc left) (span hc false (model b).ordinary 83822 2))).apply (onWire b))
    (fun right =>
      (together (weave hc (model b).ordinary (nodeAt hc (model b)) 14285 (pairMarks ++ auxMarks) 66414)
        (together (mainB hc right) (span hc true (model b).ordinary 66414 17410))).apply (onWire b)) side

set_option maxRecDepth 3500 in
theorem samePrefix (hc : Fintype.card K = 2^128) (b : Program D K I L S Q R)
    (side : Side K S Q R) : runPrefix hc b side = full hc (model b) side := by
  unfold runPrefix full gameA gameB
  rw [sameTail]

abbrev View (S I L K Id P R : Type) := Result S (Snap S I L K) (Addr Id P) R

structure Pages (S I L K Id P R : Type) where
  ref : K → View S I L K Id P R → Reference Id P
  hidden : K → View S I L K Id P R → (Id → Word) → Addr Id P → R

abbrev Observer (S I L K Id P R : Type) :=
  ScalePSI38.Cut S (Snap S I L K) K → Obs Id P R

def observe (a : Pages S I L K Id P R) (run : Observer S I L K Id P R)
    (x : Id → Word) (w : K) (v : View S I L K Id P R) :=
  Sim.evaluate (patch (a.ref w v) v.2 (a.hidden w v) x) (run (disclose w v.1))

variable [Fintype Id]
/-- Sample the entire hidden page vector before the game. Only core,
never the unrestricted escape evaluator, is treated as a measure. -/
theorem earlyPages (hc : Fintype.card K = 2^128) (b : Program D K I L S (Addr Id P) R)
    (side : Side K S (Addr Id P) R) (s : S) (d : D)
    (run : Observer S I L K Id P R) (a : Pages S I L K Id P R)
    (h : ∀ z t, UnitScore (Sim.evaluate t (run z)))
    (n : ℕ) (limit : ∀ w (v : View S I L K Id P R),
      (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    |avg (fun x => scoreReal (runPrefix hc b side s) d (observe a run x)) -
        scoreCore (full hc (model b) side s) (post run)| ≤ prefixPrice K + n / (2:ℝ)^128 := by
  rw [samePrefix]
  let G := full hc (model b) side s
  have der := completeDerivation hc (model b) side s
  have law := probability der
  have first : |avg (fun x => scoreReal G d (observe a run x)) -
      avg (fun x => scoreCore G (observe a run x))| ≤ prefixPrice K :=
    Sim.avg_gap _ _ _ (fun x => cut G (derive der) d (observe a run x) (fun _ _ => h _ _))
  have last : |avg (fun x => scoreCore G (observe a run x)) - scoreCore G (post run)| ≤
      n / (2:ℝ)^128 := by
    unfold scoreCore
    rw [avg_swap (fun x w => G.core (observe a run x w))]
    apply Sim.avg_gap
    intro w
    rw [mix law (fun x => observe a run x w)]
    apply le_trans (measureGap law _ _ ((n:ℝ)/2^128) ?_) (by rw [one_mul])
    intro v
    have z := pageGap (run (disclose w v.1)) v.2 (a.ref w v) (a.hidden w v) (h _)
      (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) n (limit w v)
    simp only [one_mul,avg_sub,avg_const] at z
    exact z
  exact (abs_sub_le _ _ _).trans (add_le_add first last)

end PSI.Refine40
