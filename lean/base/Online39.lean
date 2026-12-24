import Coordinates39

noncomputable section
namespace PSI.Cut39
open scoped Classical
open Polynomial

structure Slot where
  number : ℕ
  fromA : Bool
  label : String
  bytes : ℕ
  codec : String
  deriving Repr, DecidableEq

def online : List Slot := [
  ⟨83824,true,"input",1048576,"offset"⟩,
  ⟨83825,false,"input",1048576,"offset"⟩,
  ⟨83826,true,"commit",32,"digest"⟩,
  ⟨83827,false,"commit",32,"digest"⟩,
  ⟨83828,true,"reveal",32,"seed"⟩,
  ⟨83829,false,"reveal",32,"seed"⟩,
  ⟨83830,true,"tau",140352,"tau"⟩,
  ⟨83831,true,"ratio",1056768,"ratio"⟩,
  ⟨83832,true,"hash",1056768,"field"⟩,
  ⟨83833,false,"hash",1048576,"field"⟩,
  ⟨83834,true,"weights",1056768,"field"⟩,
  ⟨83835,false,"weights",1048576,"field"⟩,
  ⟨83836,true,"quotient",32,"field"⟩,
  ⟨83837,false,"quotient",32,"field"⟩,
  ⟨83838,false,"coeff",3751936,"field"⟩,
  ⟨83839,false,"alpha",48,"point"⟩,
  ⟨83840,true,"alpha",48,"point"⟩,
  ⟨83841,true,"den",33024,"field"⟩,
  ⟨83842,true,"sum",33024,"field"⟩,
  ⟨83843,true,"weighted",33024,"field"⟩,
  ⟨83844,false,"den",32768,"field"⟩,
  ⟨83845,false,"sum",32768,"field"⟩,
  ⟨83846,false,"weighted",32768,"field"⟩,
  ⟨83847,true,"routing.left",33024,"field"⟩,
  ⟨83848,true,"routing.right",33024,"field"⟩,
  ⟨83849,false,"roots.left",512,"field"⟩,
  ⟨83850,false,"roots.right",65536,"field"⟩,
  ⟨83851,false,"Alice.fold",16,"field"⟩,
  ⟨83852,true,"Alice.response",544,"response"⟩,
  ⟨83853,true,"Bob.fold",16,"field"⟩,
  ⟨83854,false,"Bob.response",544,"response"⟩,
  ⟨83855,true,"entry",1056768,"field"⟩,
  ⟨83856,false,"entry",1056768,"field"⟩,
  ⟨83857,true,"MAC.digest",32,"digest"⟩,
  ⟨83858,false,"MAC.digest",32,"digest"⟩,
  ⟨83859,true,"MAC.salt",32,"salt"⟩,
  ⟨83860,false,"MAC.salt",32,"salt"⟩,
  ⟨83861,true,"gate1",355008,"bits"⟩,
  ⟨83862,false,"gate1",355008,"bits"⟩,
  ⟨83863,true,"MAC.digest",32,"digest"⟩,
  ⟨83864,false,"MAC.digest",32,"digest"⟩,
  ⟨83865,true,"MAC.salt",32,"salt"⟩,
  ⟨83866,false,"MAC.salt",32,"salt"⟩,
  ⟨83867,true,"gate2",115584,"bits"⟩,
  ⟨83868,false,"gate2",115584,"bits"⟩,
  ⟨83869,true,"MAC.digest",32,"digest"⟩,
  ⟨83870,false,"MAC.digest",32,"digest"⟩,
  ⟨83871,true,"MAC.salt",32,"salt"⟩,
  ⟨83872,false,"MAC.salt",32,"salt"⟩,
  ⟨83873,true,"gate3",41280,"bits"⟩,
  ⟨83874,false,"gate3",41280,"bits"⟩,
  ⟨83875,true,"MAC.digest",32,"digest"⟩,
  ⟨83876,false,"MAC.digest",32,"digest"⟩,
  ⟨83877,true,"MAC.salt",32,"salt"⟩,
  ⟨83878,false,"MAC.salt",32,"salt"⟩,
  ⟨83879,true,"gate4",16512,"bits"⟩,
  ⟨83880,false,"gate4",16512,"bits"⟩,
  ⟨83881,true,"MAC.digest",32,"digest"⟩,
  ⟨83882,false,"MAC.digest",32,"digest"⟩,
  ⟨83883,true,"MAC.salt",32,"salt"⟩,
  ⟨83884,false,"MAC.salt",32,"salt"⟩,
  ⟨83885,true,"gate5",8256,"bits"⟩,
  ⟨83886,false,"gate5",8256,"bits"⟩,
  ⟨83887,true,"MAC.digest",32,"digest"⟩,
  ⟨83888,false,"MAC.digest",32,"digest"⟩,
  ⟨83889,true,"MAC.salt",32,"salt"⟩,
  ⟨83890,false,"MAC.salt",32,"salt"⟩,
  ⟨83891,true,"flag",8256,"bits"⟩,
  ⟨83892,false,"returnPoint",32,"field"⟩,
  ⟨83893,true,"returnCheck.left",33024,"field"⟩,
  ⟨83894,true,"returnCheck.right",33024,"field"⟩,
  ⟨83895,false,"Return.fold",16,"field"⟩,
  ⟨83896,true,"Return.response",544,"response"⟩,
  ⟨83897,true,"last",8192,"bits"⟩,
  ⟨83898,false,"last",8192,"bits"⟩,
  ⟨83899,true,"MAC.digest",32,"digest"⟩,
  ⟨83900,false,"MAC.digest",32,"digest"⟩,
  ⟨83901,true,"MAC.salt",32,"salt"⟩,
  ⟨83902,false,"MAC.salt",32,"salt"⟩]

def layers : List String := ["entry","gate1","gate2","gate3","gate4","gate5","last"]
def layerNames : List String := layers.flatMap fun t =>
  [t,t,"MAC.digest","MAC.digest","MAC.salt","MAC.salt"]

set_option maxRecDepth 3000 in
theorem locked :
    online.length = 79 ∧ online.map Slot.number = List.range' 83824 79 ∧
    ((online.take 2).map Slot.fromA = [true,false]) ∧
    ((online.take 2).map Slot.label = ["input","input"]) ∧
    ((online.drop 2).all (fun t => t.label != "input") = true) ∧
    ((online.drop 31).take 36 ++ online.drop 73).map Slot.label = layerNames ∧
    ((online.drop 73).map Slot.fromA = [true,false,true,false,true,false]) ∧
    (online.map Slot.bytes).sum + 6*32 = 14866960 := by decide

variable {D K I L S Q R : Type} [Field K] [Fintype K] [AddCommGroup L]

/-- Private precomputed reference coordinates. No callback can write these
    fields after processing the online offsets. -/
structure Bank (S I K L Q R : Type) where
  corruptA : Bool
  template : Ports I K L
  code : L → K
  read : S → I → L
  last : S → I → K
  table : S → Q → R

structure Record (S I L : Type) where
  state : S
  a : I → L
  b : I → L

def advance (b : Bank S I K L Q R) (t : Slot) (p : Record S I L) (s : S) :
    Record S I L :=
  ⟨s, if t.number = 83824 then b.read s else p.a,
      if t.number = 83825 then b.read s else p.b⟩

def ports (b : Bank S I K L Q R) (p : Record S I L) : Ports I K L :=
  { b.template with
    offset := if b.corruptA then p.a else p.b
    diff := b.code ∘ p.a
    finalOpen := b.last p.state }

omit [Field K] [Fintype K] [AddCommGroup L] in
theorem preserve (b : Bank S I K L Q R) (t : Slot) (p : Record S I L) (s : S)
    (late : 83825 < t.number) :
    (ports b (advance b t p s)).offset = (ports b p).offset ∧
    (ports b (advance b t p s)).diff = (ports b p).diff := by
  have h1 : t.number ≠ 83824 := by omega
  have h2 : t.number ≠ 83825 := by omega
  simp [ports,advance,h1,h2]

abbrev End (D K I L S Q R : Type) := G D K S (Snap S I L K) Q R

/-- A branch has a deterministic decision from the history, or detects
    a nonzero discrepancy unless the hidden point is a root. -/
inductive Verdict (D K S I L Q R : Type) [Field K] where
  | go (s : S)
  | halt (s : S)
  | reject (s : S) (out : Bool) (p : D → K[X]) (nz : ∀ d, p d ≠ 0)
      (size : ∀ d, (p d).natDegree ≤ 2^41) (escaped : End D K I L S Q R)

/-- Each packet is exposed before the next reply is chosen. For a corrupt
sender with no new honest draw one can take the one-point sample space. -/
structure Flight (D K S I L Q R : Type) [Field K] where
  Coins : Type
  [finite : Fintype Coins]
  [inhabited : Nonempty Coins]
  mask : D → K → K → Equiv.Perm Coins
  process : Coins → Verdict D K S I L Q R

attribute [instance] Flight.finite Flight.inhabited

def halt (b : Bank S I K L Q R) (s : S) : End D K I L S Q R :=
  leaf (.halt s,b.table s)

def dispatch (b : Bank S I K L Q R) (next : S → End D K I L S Q R) :
    Verdict D K S I L Q R → End D K I L S Q R
  | .go s => next s
  | .halt s => halt b s
  | .reject s out p _ _ escaped =>
      exceptional (root out p) escaped (halt b s)

def execute (b : Bank S I K L Q R) (flight : Slot → Record S I L → Flight D K S I L Q R) :
    List Slot → Record S I L → End D K I L S Q R
  | [],p => leaf (.ready (snap (ports b p) p.state),b.table p.state)
  | t::ts,p =>
    let a := flight t p
    draw a.mask (fun y => dispatch b (fun s => execute b flight ts (advance b t p s))
      (a.process y))

def fee (K : Type) [Fintype K] : ℝ := ((2^41:ℕ) : ℝ)/(Fintype.card K : ℝ)

theorem flightProof (hc : Fintype.card K = 2^128) (phase : Bool)
    (b : Bank S I K L Q R) (flight : Slot → Record S I L → Flight D K S I L Q R)
    (ts : List Slot) (p : Record S I L) :
    Derives hc phase (ts.length * fee K) (execute b flight ts p) := by
  induction ts generalizing p with
  | nil =>
    simp only [execute,List.length_nil,Nat.cast_zero,zero_mul]
    exact .finish _ _
  | cons t ts ih =>
    have hn : 0 ≤ fee K := by unfold fee; positivity
    simp only [execute,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply Derives.mask
    intro y
    cases (flight t p).process y with
    | go s => exact .weaken (ih _) (le_add_of_nonneg_right hn)
    | halt s => exact .weaken (.finish _ _) (by positivity)
    | reject s out P nz sz escaped =>
      exact .weaken (.first out P (2^41) nz sz _ _ (.finish _ _))
        (by rw [add_zero]; exact le_add_of_nonneg_left (by positivity : 0 ≤ (ts.length:ℝ) * fee K))

theorem onlineJoint (hc : Fintype.card K = 2^128) (b : Bank S I K L Q R)
    (flight : Slot → Record S I L → Flight D K S I L Q R) (p : Record S I L)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) (d : D) :
    |scoreReal (execute b flight online p) d (post run) -
     scoreCore (execute b flight online p) (post run)| ≤ 79 * fee K := by
  have z := jointCut (flightProof hc false b flight online p) d run h
  rw [locked.1] at z
  exact z

end PSI.Cut39
