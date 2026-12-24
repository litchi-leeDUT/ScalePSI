import Packet40
import Joint40

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical

inductive Action (D K S I L Q R : Type) [Field K] where
  | accept (state : S)
  | stop (state : S)
  | check (state : S) (out : Bool) (m : D → BadOpen K) (escaped : End D K I L S Q R)

variable {D K S I L Q R : Type} [Field K]
abbrev Answer := Action D K S I L Q R
abbrev Score (S I L K Q R : Type) := Result S (Snap S I L K) Q R → ℝ
abbrev Script (D K S I L Q R : Type) [Field K] (c : Bool) :=
  (t : Slot) → Record S I L → Packet D K (Action D K S I L Q R) (kind c t)

def verdict : Action D K S I L Q R → Verdict D K S I L Q R
  | .accept s => .go s
  | .stop s => .halt s
  | .check s out m escaped =>
    .reject s out (fun d => (m d).hits (m d).candidates)
      (fun d => (m d).nonzero _) (fun d => ((m d).cost _).trans (m d).bounded) escaped

/-- The scalar test is evaluated directly on the raw path. The exceptional
continuation may still reject, e.g. due to another coordinate. -/
def direct (b : Bank S I K L Q R) (d : D) (w k : K)
    (f : Score S I L K Q R) (next : S → ℝ) : Action D K S I L Q R → ℝ
  | .accept s => next s
  | .stop s => f (.halt s,b.table s)
  | .check s out m escaped =>
    if (m d).residual (if out then w else k) ∈ (m d).candidates
      then escaped.real d w k f else f (.halt s,b.table s)

variable [Fintype K] [AddCommGroup L]

omit [Fintype K] [AddCommGroup L] in
lemma directEq (b : Bank S I K L Q R) (d : D) (w k : K) (f : Score S I L K Q R)
    (next : S → End D K I L S Q R) (a : Action D K S I L Q R) :
    direct b d w k f (fun s => (next s).real d w k f) a =
      (dispatch b next (verdict a)).real d w k f := by
  cases a with
  | accept => rfl
  | stop => rfl
  | check s out m esc =>
    simp only [direct,verdict,dispatch,exceptional,root,BadOpen.exactHit,halt,leaf]

def flights {c : Bool} (g : Script D K S I L Q R c) (t : Slot) (p : Record S I L) :
    Flight D K S I L Q R :=
  let a := compile (g t p)
  { Coins := a.C, mask := a.encode, process := fun y => verdict (a.read y) }

def physical (b : Bank S I K L Q R) (g : Script D K S I L Q R b.corruptA)
    (d : D) (w k : K) (f : Score S I L K Q R) : List Slot → Record S I L → ℝ
  | [],p => f (.ready (snap (ports b p) p.state),b.table p.state)
  | t::ts,p =>
    let a := compile (g t p)
    avg (fun r => direct b d w k f
      (fun s => physical b g d w k f ts (advance b t p s)) (a.raw d w k r))

theorem refines (b : Bank S I K L Q R) (g : Script D K S I L Q R b.corruptA)
    (d : D) (w k : K) (f : Score S I L K Q R) (ts : List Slot) (p : Record S I L) :
    physical b g d w k f ts p = (execute b (flights g) ts p).real d w k f := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    simp only [physical,execute,draw,flights]
    apply avg_ext
    intro r
    simp only [ih,Sampler.same]
    exact directEq b d w k f (fun s => execute b (flights g) ts (advance b t p s)) _

theorem rawOnline (hc : Fintype.card K = 2^128) (b : Bank S I K L Q R)
    (g : Script D K S I L Q R b.corruptA) (p : Record S I L)
    (run : ScalePSI38.Cut S (Snap S I L K) K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) (d : D) :
    |avg (fun w => avg (fun k => physical b g d w k (post run w) online p)) -
     scoreCore (execute b (flights g) online p) (post run)| ≤ 79 * fee K := by
  simp only [refines]
  exact onlineJoint hc b (flights g) p run h d

end PSI.Refine40
