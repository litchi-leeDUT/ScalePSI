import Pipeline41

noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical
variable {D K I L S Q R : Type} [Field K] [Fintype K] [AddCommGroup L]

/-- Every earlier old-key gate has already either stopped or continued.
The main test uses no artificial second survival weight. -/
def leftFinal (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R)
    (l : Shift K S Q R) : Paths D K S I L Q R := fun s =>
  main (l.test s) (l.target s) (fun k => aborted ∘ l.stop s k)
    (fun y => (span hc false p.ordinary 83822 2).apply (suffix p) (l.reply s y))

theorem leftCost (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R)
    (l : Shift K S Q R) (s : S) :
    Sound (toll+(↑(2:ℕ)*fee K+79*fee K)) (leftFinal hc p l s) := by
  have postOK := (span hc false p.ordinary 83822 2).cert _ (suffixPrice hc p false)
  exact mainSound hc _ _ _ _ (fun _ => probability (postOK _)) (fun _ => derive (postOK _))

def rightFinal (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R)
    (r : Project K S Q R) : Tail D K I L S Q R := fun s =>
  step (bob false r.P r.g r.valid (by positivity) (by positivity)
    (r.F s) (r.target s) r.pack r.law (aborted ∘ r.stop s))
      (fun y => (span hc false p.ordinary 66414 17410).apply (suffix p) (r.reply s y))

theorem rightCost (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R)
    (r : Project K S Q R) (s : S) :
    Sound (toll+(↑(17410:ℕ)*fee K+79*fee K)) (fun _ => rightFinal hc p r s) := by
  have postOK := (span hc false p.ordinary 66414 17410).cert _ (suffixPrice hc p false)
  have z : Derives hc false (toll+(↑(17410:ℕ)*fee K+79*fee K)) (rightFinal hc p r s) :=
    .weaken (.mainB _ _ _ _ _ _ _ _ _ _ _ (fun _ => postOK _))
      (add_le_add (projectionFee hc) le_rfl)
  exact liftFixed _ (probability z) (derive z)

def protocol (hc : Fintype.card K = 2^128) (h : Screen S K Q R)
    (b : Program D K I L S Q R) (side : Side K S Q R) : Paths D K S I L Q R :=
  let p := model b
  match side with
  | .inl l => early hc h p (leftFinal hc p l) 14285 (pairMarks ++ auxMarks) 83822
  | .inr r => early hc h p (fun s _ => rightFinal hc p r s) 14285 (pairMarks ++ auxMarks) 66414

omit [Field K] in
theorem changeCost {ε η : ℝ} {A : Type} {g : Family D K A} (h : Sound ε g) (he : ε = η) :
    Sound η g := he ▸ h

set_option maxRecDepth 3000 in
theorem bothSides (hc : Fintype.card K = 2^128) (h : Screen S K Q R)
    (b : Program D K I L S Q R) (side : Side K S Q R) (s : S) :
    Sound (prefixPrice K) (protocol hc h b side s) := by
  have h1 : 0 ≤ toll := by unfold toll; positivity
  have h2 : 0 ≤ fee K := by unfold fee; positivity
  cases side with
  | inl l =>
    refine changeCost (earlySound hc h (model b) _ (leftCost hc _ l) (by positivity)
      14285 (pairMarks ++ auxMarks) 83822 s) ?_
    rw [checkpoints.2.2.2.1,List.length_append,checkpoints.1,checkpoints.2.1]
    unfold prefixPrice
    push_cast
    ring
  | inr r =>
    refine changeCost (earlySound hc h (model b) _ (rightCost hc _ r) (by positivity)
      14285 (pairMarks ++ auxMarks) 66414 s) ?_
    rw [checkpoints.2.2.1,List.length_append,checkpoints.1,checkpoints.2.1]
    unfold prefixPrice
    push_cast
    ring

end PSI.Reduction41
