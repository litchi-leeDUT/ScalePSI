import Joined40

noncomputable section
namespace PSI.Refine40
open Cut39
open scoped Classical

variable {D K I L S R P Id : Type}
/-- 'none' is the one registered honest output difference. All other
specified hidden page differences use the 'some' coordinates. -/
def splitKey (codec : Word ≃ K) : (Option Id → Word) ≃ (Id → Word) × K where
  toFun h := (fun i => h (some i),codec (h none))
  invFun z := fun i => match i with
    | none => codec.symm z.2
    | some j => z.1 j
  left_inv := by intro h; funext i; cases i <;> simp
  right_inv := by intro z; simp

variable [Field K] [Fintype K] [AddCommGroup L]

structure Start (D K I L S Id P R : Type) [Field K] [Fintype K] where
  code : Program D K I L S (Addr Id P) R
  side : Side K S (Addr Id P) R
  state : S
  pages : Pages S I L K Id P R


def actualAt (hc : Fintype.card K = 2^128) (codec : Word ≃ K) (b : Start D K I L S Id P R)
    (run : Observer S I L K Id P R) (d : D) (x : Option Id → Word) :=
  let w := codec (x none)
  avg (fun k => (runPrefix hc b.code b.side b.state).real d w k
    (observe b.pages run (fun i => x (some i)) w))

def commonAt (hc : Fintype.card K = 2^128) (b : Start D K I L S Id P R)
    (run : Observer S I L K Id P R) :=
  scoreCore (full hc (model b.code) b.side b.state) (post run)

variable [Fintype Id]

theorem keyJoint (hc : Fintype.card K = 2^128) (codec : Word ≃ K) (b : Start D K I L S Id P R)
    (run : Observer S I L K Id P R) (d : D)
    (h : ∀ z t, UnitScore (Sim.evaluate t (run z)))
    (n : ℕ) (limit : ∀ w (v : View S I L K Id P R),
      (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    |avg (actualAt hc codec b run d) - commonAt hc b run| ≤ prefixPrice K + n / (2:ℝ)^128 := by
  let f := fun (x : Id → Word) (w : K) =>
    avg (fun k => (runPrefix hc b.code b.side b.state).real d w k (observe b.pages run x w))
  have reindex : avg (actualAt hc codec b run d) = avg (fun x => avg (f x)) :=
    (avg_equiv (splitKey codec) (fun z => f z.1 z.2)).trans (avg_prod f)
  rw [reindex]
  exact earlyPages hc b.code b.side b.state d run b.pages h n limit

lemma move {H A B : Type} [AddCommGroup H] [AddCommGroup A] [Fintype A]
    [Fintype H] [Fintype B] (e : Equiv.Perm ((H × A) × B))
    (g : ((H × A) × B) → ((H × A) × B) → H → A → ℝ) :
    avg (fun r => avg (fun x : H × A => g r (e r) (x.1+r.1.1) (x.2+r.1.2))) =
      avg (fun z => avg (fun y => avg (g (e.symm z) z y))) := by
  rw [← avg_equiv e (fun z => avg (fun y => avg (g (e.symm z) z y)))]
  apply avg_ext
  intro r
  rw [e.symm_apply_apply,← avg_prod (g r (e r))]
  exact avg_equiv (Equiv.addRight r.1) (fun x => g r (e r) x.1 x.2)

variable {N : Type} {U : N → Type} {V : Option Id → Type}
  [Fintype N] [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
/-- From frozen projections and fresh raw free coordinates. start can use
all public masks and targets, even the other side's choice vector. Neither
the output difference nor the hidden page vector is an input to start. -/
theorem registeredJoint (hc : Fintype.card K = 2^128) (codec : Word ≃ K)
    (ds : N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Tape U V → Tape U V → Row U → Start D K I L S Id P R)
    (run : Observer S I L K Id P R) (d : D)
    (h : ∀ z t, UnitScore (Sim.evaluate t (run z)))
    (n : ℕ) (limit : ∀ w (v : View S I L K Id P R),
      (Sim.logOf v.2 (run (disclose w v.1))).length ≤ n) :
    let e := both ds ur vs wr
    |avg (fun r => avg (fun x : Hidden U V =>
      actualAt hc codec (start r (e r) (x.1+r.1.1)) run d (x.2+r.1.2))) -
     avg (fun z => avg (fun y => commonAt hc (start (e.symm z) z y) run))| ≤
        prefixPrice K + n / (2:ℝ)^128 := by
  intro e
  rw [move e (fun r z y => actualAt hc codec (start r z y) run d)]
  apply Sim.avg_gap
  intro z
  apply Sim.avg_gap
  intro y
  exact keyJoint hc codec (start (e.symm z) z y) run d h n limit

/-- A genuine normalized distribution, averaged over the same inverse
tape as the simulator, before the comparator attaches the output key. -/
theorem referenceLaw (hc : Fintype.card K = 2^128)
    (ds : N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Tape U V → Tape U V → Row U → Start D K I L S Id P R) :
    let e := both ds ur vs wr
    Measure (View S I L K Id P R) (fun test => avg (fun z => avg (fun y =>
      let b := start (e.symm z) z y
      (full hc (model b.code) b.side b.state).core test))) 1 := by
  intro e
  let g := fun z y =>
    let b := start (e.symm z) z y
    (full hc (model b.code) b.side b.state).core
  have m (z : Tape U V) (y : Row U) : Measure _ (g z y) 1 := commonProbability hc _ _ _
  have n (z : Tape U V) : Measure _ (fun f => avg (fun y => g z y f)) 1 := by
    simpa only [avg_const] using Measure.mean (g z) (fun _ => 1) (m z)
  simpa only [avg_const] using Measure.mean (fun z f => avg (fun y => g z y f)) (fun _ => 1) n

end PSI.Refine40
