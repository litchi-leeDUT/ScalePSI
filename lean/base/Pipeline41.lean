import Fresh41
import Freeze41
import Joined40

noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical
variable {D K I L S Q R : Type} [Field K] [Fintype K] {ε : ℝ}

abbrev View (S I L K Q R : Type) := Result S (Snap S I L K) Q R
abbrev Paths (D K S I L Q R : Type) := S → Family D K (View S I L K Q R)

/-- At each record an old-key acceptance predicate can be computed from
the reference history. Rejection retains that record's table. -/
structure Screen (S K Q R : Type) where
  pass : ℕ → S → K → Bool
  abort : ℕ → S → K → S × (Q → R)

def screened (h : Screen S K Q R) (j : ℕ) (p : Ordinary D K I L S Q R)
    (n : Paths D K S I L Q R) : Paths D K S I L Q R := fun s k =>
  let t := p.flight j s
  draw t.mask (fun x => match t.process x with
    | .go y => select (h.pass j y) (aborted ∘ h.abort j y) (n y) k
    | .halt y => leaf (.halt y,p.table y)
    | .reject y out P _ _ esc => exceptional (root out P) esc (leaf (.halt y,p.table y)))

theorem screenedSound (h : Screen S K Q R) (j : ℕ) (p : Ordinary D K I L S Q R)
    (n : Paths D K S I L Q R) (hn : ∀ s, Sound ε (n s)) (ne : 0 ≤ ε) (s : S) :
    Sound (fee K + ε) (screened h j p n s) := by
  have nf : 0 ≤ fee K := by unfold fee; positivity
  have weaken {a b : ℝ} {g : Family D K (View S I L K Q R)} (z : Sound a g) (ab : a ≤ b) :
      Sound b g := ⟨z.law,fun d f hf r hr => (z.gap d f hf r hr).trans ab⟩
  unfold screened
  apply drawSound
  intro x
  cases (p.flight j s).process x with
  | go y => exact weaken (selectSound _ _ _ (hn y)) (le_add_of_nonneg_left nf)
  | halt y => exact weaken (done _) (add_nonneg nf ne)
  | reject y out P nz sz esc =>
    apply weaken (liftFixed _ (.atom _) (guardValid out P (2^41) nz sz esc _ (leafValid false _)))
    exact add_le_add le_rfl ne

def many (h : Screen S K Q R) (p : Ordinary D K I L S Q R)
    (n : Paths D K S I L Q R) : ℕ → ℕ → Paths D K S I L Q R
  | _,0 => n
  | j,m+1 => screened h j p (many h p n (j+1) m)

theorem manySound (h : Screen S K Q R) (p : Ordinary D K I L S Q R)
    (n : Paths D K S I L Q R) (hn : ∀ s, Sound ε (n s)) (ne : 0 ≤ ε) (j m : ℕ) (s : S) :
    Sound (m*fee K + ε) (many h p n j m s) := by
  induction m generalizing s j with
  | zero => simpa only [many,Nat.cast_zero,zero_mul,zero_add] using hn s
  | succ m ih =>
    have nf : 0 ≤ fee K := by unfold fee; positivity
    rw [many,show ((↑(m+1):ℝ)*fee K + ε) = fee K + (m*fee K + ε) by push_cast; ring]
    exact screenedSound h j p _ (ih (j+1)) (by positivity) s

def atMark (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R) (j : ℕ)
    (n : Paths D K S I L Q R) : Paths D K S I L Q R := fun s k =>
  (nodeAt hc p j).apply (fun t => n t k) s

theorem atMarkSound (hc : Fintype.card K = 2^128) (p : Backend D K I L S Q R) (j : ℕ)
    (n : Paths D K S I L Q R) (hn : ∀ t, Sound ε (n t)) (s : S) :
    Sound (toll+ε) (atMark hc p j n s) := by
  have auxRef (a : Shift K S Q R) :
      Sound (toll+ε) (fun k => (aux hc true a).apply (fun t => n t k) s) := by
    let stop := fun k => aborted (P:=Snap S I L K) ∘ a.stop s k
    let base := oldShift hc _ (a.safe s) (a.test s) (a.target s) stop
    apply layerSound (fresh false base) _ (fun y => n (a.reply s y)) (fun _ => hn _)
    simp only [fresh,avg_const]
    exact oldRej hc _ (a.safe s) (a.test s) (a.target s) stop
  unfold atMark nodeAt
  split
  · exact auxRef _
  · split
    · exact auxRef _
    · let a := p.pairs j
      apply layerSound (double hc false _ (a.legal s) (aborted ∘ a.stop s)) _
        (fun y => n (a.reply s y)) (fun _ => hn _)
      simp only [double,avg_const]
      unfold mass
      rw [← avg_prod (a.pass s)]
      exact measureRej (fun y : K × K => a.pass s y.1 y.2) (fun _ => a.legal s _ _) _

def early (hc : Fintype.card K = 2^128) (h : Screen S K Q R) (p : Backend D K I L S Q R)
    (n : Paths D K S I L Q R) : ℕ → List ℕ → ℕ → Paths D K S I L Q R
  | i,[],j => many h p.ordinary n i (j-i)
  | i,u::us,j => many h p.ordinary (atMark hc p u (early hc h p n u us j)) i (u-i)

theorem earlySound (hc : Fintype.card K = 2^128) (h : Screen S K Q R)
    (p : Backend D K I L S Q R) (n : Paths D K S I L Q R) (hn : ∀ s, Sound ε (n s))
    (ne : 0 ≤ ε) (i : ℕ) (js : List ℕ) (j : ℕ) (s : S) :
    Sound (widths i js j * fee K + js.length*toll + ε) (early hc h p n i js j s) := by
  induction js generalizing i s with
  | nil =>
    simp only [widths,List.length_nil,Nat.cast_zero,zero_mul,add_zero,early]
    exact manySound h p.ordinary n hn ne i _ s
  | cons u us ih =>
    rw [early,widths,List.length_cons]
    have ha : 0 ≤ toll := by unfold toll; positivity
    have hb : 0 ≤ fee K := by unfold fee; positivity
    have eqn : ((↑((u-i)+widths u us j):ℝ)*fee K + ↑(us.length+1)*toll + ε) =
        (u-i:ℕ)*fee K + (toll + (widths u us j*fee K + us.length*toll + ε)) := by
      push_cast
      ring
    rw [eqn]
    exact manySound h p.ordinary _ (atMarkSound hc p u _ (ih u)) (by positivity) i _ s

end PSI.Reduction41
