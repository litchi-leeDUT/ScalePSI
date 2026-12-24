import Mass39

noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical

/-- Single: S b. Dual: S t b, where t is group 2, b is group 1. -/
inductive Gate (K : Type) where
  | single (ok : K → Bool)
  | pair (ok : K → K → Bool)

namespace Gate
variable {K : Type} [Field K] [Fintype K]
def test (g : Gate K) (t b : K) : Bool :=
  match g with
  | .single ok => ok b
  | .pair ok => ok t b

def rate (g : Gate K) (t b : K) : ℝ := if g.test t b then 1 else 0
def risk (g : Gate K) : ℕ := match g with | .single _ => 0 | .pair _ => 1
def dir (g : Gate K) (u : K) := match g with | .single _ => 0 | .pair _ => u

/-- In characteristic two, b - k - t*u = k+b+u*t. The unused
second hole and u for a singleton are independent dummy draws. -/
def run (g : Gate K) (k : K) (stop : ℝ) (f : K → K → ℝ) :=
  avg fun t => avg fun b => if g.test t b then
    avg (fun u => f u (b - t * g.dir u - k)) else stop

def factor (g : Gate K) (smooth : Bool) (u e k : K) :=
  if smooth && g.risk == 1 then mass g.rate else density g.rate k (g.dir u) e

omit [Field K] [Fintype K] in
theorem rateOK (g : Gate K) (t b : K) : UnitScore (g.rate t b) := by
  unfold rate
  split <;> simp [UnitScore]

theorem massOK (g : Gate K) : UnitScore (mass g.rate) :=
  Sim.unit_avg _ fun t => Sim.unit_avg _ (g.rateOK t)

theorem factorOK (g : Gate K) (s : Bool) (u e k : K) : UnitScore (g.factor s u e k) := by
  unfold factor
  split
  · exact g.massOK
  · exact Sim.unit_avg _ fun _ => g.rateOK _ _

theorem singleFactor (ok : K → Bool) (s : Bool) (u e k : K) :
    (Gate.single ok).factor s u e k = if ok (e+k) then 1 else 0 := by
  simp [factor,risk,density,rate,test,dir]

theorem swap (g : Gate K) (k : K) (stop : ℝ) (f : K → K → ℝ) :
    g.run k stop f = (1-mass g.rate)*stop +
      avg (fun u => avg (fun e => g.factor false u e k * f u e)) := by
  let loss (t b : K) := (1-g.rate t b)*stop
  let live (t b u : K) := g.rate t b * f u (b-t*g.dir u-k)
  have h (t b : K) :
      (if g.test t b then avg (fun u => f u (b-t*g.dir u-k)) else stop) =
       loss t b + avg (live t b) := by
    cases h : g.test t b <;> simp [loss,live,rate,h]
  have re (t u : K) :
      avg (fun b => live t b u) = avg (fun e => g.rate t (e+k+t*g.dir u)*f u e) := by
    rw [← avg_equiv (Equiv.addRight (k+t*g.dir u)) (fun b => live t b u)]
    apply avg_ext
    intro e
    simp [live,← add_assoc]
  unfold run
  simp_rw [h,avg_add]
  congr 1
  · unfold loss mass
    simp_rw [avg_mul,avg_sub,avg_const]
  · simp_rw [avg_swap (live _),re]
    rw [avg_swap]
    apply avg_ext
    intro u
    rw [avg_swap]
    simp [factor,density,smul_eq_mul,avg_mul]

theorem smoothGap (hc : Fintype.card K = 2^128) (g : Gate K) (k : K)
    (f : K → K → ℝ) (hf : ∀ u e, UnitScore (f u e)) :
    |avg (fun u => avg (fun e => g.factor false u e k * f u e)) -
      avg (fun u => avg (fun e => g.factor true u e k * f u e))| ≤
       g.risk * toll := by
  cases g with
  | single ok => simp [singleFactor,risk]
  | pair ok =>
    simpa only [factor,risk,dir,Bool.false_and,Bool.true_and,beq_self_eq_true,
      Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul] using
      compress128 hc (Gate.pair ok).rate (Gate.pair ok).rateOK k f hf

theorem runOK (g : Gate K) (k : K) (stop : ℝ) (f : K → K → ℝ)
    (hs : UnitScore stop) (hf : ∀ u e, UnitScore (f u e)) :
    UnitScore (g.run k stop f) := by
  apply Sim.unit_avg
  intro t
  apply Sim.unit_avg
  intro b
  split
  · exact Sim.unit_avg _ fun _ => hf _ _
  · exact hs

end Gate
end PSI.Window42
