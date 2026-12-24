import Pipeline39

/- Fixed normalized prefix. Physical locations are milestones of the
hybrid argument. Insertion marks a substitution, not another message. -/
noncomputable section
namespace PSI.Cut39
variable {D K I L S Q R : Type} [Field K] [Fintype K] {hc : Fintype.card K = 2^128}

def nop (hc : Fintype.card K = 2^128) (a : Bool) :
    Segment hc D I L S Q R a a 0 where
  apply := id
  cert _ h s := by rw [zero_add]; exact h s

def span (hc : Fintype.card K = 2^128) (a : Bool) (p : Ordinary D K I L S Q R) :
    (j n : ℕ) → Segment hc D I L S Q R a a (n*fee K)
  | _,0 => retariff (nop hc a) (by simp)
  | j,n+1 => retariff (together (emit hc a p j) (span hc a p (j+1) n))
      (by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm])

def pairMarks : List ℕ :=
  [16937,16945,16953,16961,16972,16980,16988,16996,17015,17023,17031,17042,23637,23644]
def auxMarks : List ℕ := [31526,53092]

def widths : ℕ → List ℕ → ℕ → ℕ
  | i,[],k => k-i
  | i,j::js,k => (j-i)+widths j js k

theorem checkpoints :
    pairMarks.length = 14 ∧ auxMarks.length = 2 ∧
    widths 14285 (pairMarks ++ auxMarks) 66414 = 52129 ∧
    widths 14285 (pairMarks ++ auxMarks) 83822 = 69537 ∧
    14285 + 69537 + 2 + 79 = 83903 ∧ 14285 + 52129 + 17410 + 79 = 83903 := by decide

def weave (hc : Fintype.card K = 2^128) (p : Ordinary D K I L S Q R)
    (node : ℕ → Segment hc D I L S Q R true true toll) :
    (i : ℕ) → (js : List ℕ) → (k : ℕ) →
       Segment hc D I L S Q R true true (widths i js k * fee K + js.length * toll)
  | i,[],k => retariff (span hc true p i (k-i)) (by simp [widths])
  | i,j::js,k =>
      retariff (together (span hc true p i (j-i))
        (together (node j) (weave hc p node j js k))) (by
          simp only [widths,List.length_cons,Nat.cast_add,Nat.cast_one]
          exact le_of_eq (by ring))

structure Backend (D K I L S Q R : Type) [Field K] where
  ordinary : Ordinary D K I L S Q R
  pairs : ℕ → Block K S Q R
  old : Shift K S Q R
  output : Shift K S Q R
  bank : S → Bank S I K L Q R
  onlineFlight : S → Slot → Record S I L → Flight D K S I L Q R

variable [AddCommGroup L]
def nodeAt (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R) (j : ℕ) :
    Segment hc D I L S Q R true true toll :=
  if j = 31526 then aux hc true b.old else
  if j = 53092 then aux hc true b.output else group hc true (b.pairs j)

def suffix (b : Backend D K I L S Q R) : Tail D K I L S Q R :=
  fun s => execute (b.bank s) (b.onlineFlight s) online ⟨s,0,0⟩

theorem suffixPrice (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (a : Bool) (s : S) : Derives hc a (79*fee K) (suffix b s) := by
  have h := flightProof hc a (b.bank s) (b.onlineFlight s) online ⟨s,0,0⟩
  rw [locked.1] at h
  exact h

def prefixPrice (K : Type) [Fintype K] := 69618*fee K + 17*toll

def gameA (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (left : Shift K S Q R) : Tail D K I L S Q R :=
  (together (weave hc b.ordinary (nodeAt hc b) 14285 (pairMarks ++ auxMarks) 83822)
    (together (mainA hc left) (span hc false b.ordinary 83822 2))).apply (suffix b)

def gameB (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (right : Project K S Q R) : Tail D K I L S Q R :=
  (together (weave hc b.ordinary (nodeAt hc b) 14285 (pairMarks ++ auxMarks) 66414)
    (together (mainB hc right) (span hc true b.ordinary 66414 17410))).apply (suffix b)

set_option maxRecDepth 3000 in
theorem deriveA (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (left : Shift K S Q R) (s : S) :
    Derives hc true (prefixPrice K) (gameA hc b left s) := by
  unfold gameA
  apply Derives.weaken (Segment.cert _ _ (suffixPrice hc b false) s)
  rw [checkpoints.2.2.2.1, List.length_append,checkpoints.1,checkpoints.2.1]
  unfold prefixPrice
  push_cast
  exact le_of_eq (by ring)

set_option maxRecDepth 3000 in
theorem deriveB (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (right : Project K S Q R) (s : S) :
    Derives hc true (prefixPrice K) (gameB hc b right s) := by
  unfold gameB
  apply Derives.weaken (Segment.cert _ _ (suffixPrice hc b true) s)
  rw [checkpoints.2.2.1, List.length_append,checkpoints.1,checkpoints.2.1]
  unfold prefixPrice
  push_cast
  exact le_of_eq (by ring)

def full (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) : Tail D K I L S Q R :=
  Sum.elim (gameA hc b) (gameB hc b) side

theorem completeDerivation (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S) :
    Derives hc true (prefixPrice K) (full hc b side s) := by
  cases side with
  | inl l => exact deriveA hc b l s
  | inr r => exact deriveB hc b r s

theorem normalized62 (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) (d : D) :
    |scoreReal (full hc b side s) d (post run) - scoreCore (full hc b side s) (post run)|
      ≤ prefixPrice K :=
  jointCut (completeDerivation hc b side s) d run h

theorem normalizedTransfer (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) (d dummyInput : D) :
    |scoreReal (full hc b side s) d (post run) -
      avg (fun v => scoreReal (full hc b side s) dummyInput (fun _ => post run v))|
      ≤ 2*prefixPrice K :=
  jointTransfer (completeDerivation hc b side s) d dummyInput run h

omit [Field K] in
theorem prefixBound (hc : Fintype.card K = 2^128) :
    prefixPrice K < 462 / (10:ℝ)^21 := by
  norm_num [prefixPrice,fee,hc,toll]
end PSI.Cut39
