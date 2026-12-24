import Online39
import Sampling

noncomputable section
namespace PSI.Refine40
open Cut39 Polynomial
open scoped Classical
variable {K J : Type} [Field K]

/-- A verifier's arithmetic on authenticated lines. Public constants
and the line references are shared across all occurrences of a wire. -/
inductive Form (K J : Type) where
  | pub (a : K)
  | line (i : J)
  | plus (p q : Form K J)
  | times (p q : Form K J)

namespace Form
def height : Form K J → ℕ
  | .pub _ => 0
  | .line _ => 1
  | .plus p q => max p.height q.height
  | .times p q => p.height + q.height

def checkAt (keys : J → K) : Form K J → K
  | .pub a => a
  | .line i => keys i
  | .plus p q => p.checkAt keys + q.checkAt keys
  | .times p q => p.checkAt keys * q.checkAt keys

def poly (c : K) (keys witness : J → K) : Form K J → K[X]
  | .pub a => C a
  | .line i => C (keys i - c * witness i) + X * C (witness i)
  | .plus p q => p.poly c keys witness + q.poly c keys witness
  | .times p q => p.poly c keys witness * q.poly c keys witness

theorem agrees (c : K) (keys witness : J → K) (e : Form K J) :
    (e.poly c keys witness).eval c = e.checkAt keys := by
  induction e <;> simp_all [poly,checkAt]
  ring

theorem degreeBound (c : K) (keys witness : J → K) (e : Form K J) :
    (e.poly c keys witness).natDegree ≤ e.height := by
  induction e with
  | pub a => simp [poly,height]
  | line i =>
    rw [poly,height]
    apply (natDegree_add_le ..).trans
    apply max_le (by rw [natDegree_C]; decide)
    exact (natDegree_mul_le ..).trans (by simp)
  | plus p q hp hq => exact (natDegree_add_le ..).trans (max_le_max hp hq)
  | times p q hp hq => exact (natDegree_mul_le ..).trans (Nat.add_le_add hp hq)

theorem response (c : K) (keys witness : J → K) (e : Form K J) (h : e.height ≤ 33)
    (r : Pad K 32) :
    let p := e.poly c keys witness
    Sim.simulateProof c (e.checkAt keys)
      (Sim.witnessMask c p ((e.degreeBound c keys witness).trans h) r) =
      p + (X - C c) * r.val :=
  proofCoordinate c _ _ ((e.degreeBound c keys witness).trans h) (e.agrees c keys witness) r
end Form

/-- One erroneous coordinate of a batched opening. Multiple possible
digest preimages and repeated guesses are allowed. -/
structure BadOpen (K : Type) [Field K] where
  refTag : K
  own : K
  actual : K
  sent : K
  wrong : actual + sent ≠ 0
  candidates : List K
  bounded : candidates.length ≤ 2^41

namespace BadOpen
def residual (m : BadOpen K) (x : K) := m.refTag + (m.own+x)*(m.actual+m.sent)
def point (m : BadOpen K) (y : K) := (y-m.refTag)/(m.actual+m.sent) - m.own

theorem invert (m : BadOpen K) (x y : K) :
    x = m.point y ↔ m.residual x = y := by
  unfold point residual
  rw [eq_sub_iff_add_eq,eq_div_iff m.wrong,eq_sub_iff_add_eq,add_comm x,add_comm _ m.refTag]

def hits (m : BadOpen K) : List K → K[X]
  | [] => 1
  | y::ys => (X-C (m.point y)) * m.hits ys

theorem nonzero (m : BadOpen K) (ys : List K) : m.hits ys ≠ 0 := by
  induction ys with
  | nil => simp [hits]
  | cons y ys ih => exact mul_ne_zero (X_sub_C_ne_zero _) ih

theorem cost (m : BadOpen K) (ys : List K) : (m.hits ys).natDegree ≤ ys.length := by
  induction ys with
  | nil => simp [hits]
  | cons y ys ih =>
    rw [hits]
    apply (natDegree_mul_le ..).trans
    rw [natDegree_X_sub_C,List.length_cons,add_comm]
    exact Nat.add_le_add_right ih _

theorem exactHit (m : BadOpen K) (x : K) (ys : List K) :
    (m.hits ys).eval x = 0 ↔ m.residual x ∈ ys := by
  induction ys with
  | nil => simp [hits]
  | cons y ys ih => simp [hits,sub_eq_zero,m.invert,ih]

end BadOpen
end PSI.Refine40
