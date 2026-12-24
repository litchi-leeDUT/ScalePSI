import Factors42
noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical

/-- A prefix tree can terminate after any visible packet. A last packet
may stand for refusal, release, or a cut anywhere in the execution.
X is the complete private body tape. Only the raw bijections can read it.
The strategy sees the transformed packets and can select any child. -/
inductive Tree (I K X O : Type) where
 | last (o : O)
 | draw {Y : Type} [Fintype Y] [Nonempty Y]
     (perm : X → (I → K) → Equiv.Perm Y) (next : Y → Tree I K X O)
 | audit (i : I) (g : Gate K) (fail : O) (next : K → K → Tree I K X O)

namespace Tree
variable {I K X O : Type} [Field K] [Fintype K] [Fintype I]

def raw (x : X) (k : I → K) (f : O → ℝ) : Tree I K X O → ℝ
 | .last o => f o
 | @Tree.draw _ _ _ _ _ _ _ π n => avg fun y => raw x k f (n (π x k y))
 | .audit i g a n => g.run (k i) (f a) (fun u e => raw x k f (n u e))

/-- Enumerate the public choices first. This is a positive functional;
mass is a probability only after applying the terminal weights. -/
def paths (s : Bool) (f : Weights I K → O → ℝ) :
    Tree I K X O → Weights I K → ℝ
 | .last o,p => f p o
 | @Tree.draw _ _ _ _ _ _ _ _ n,p => avg fun y => paths s f (n y) p
 | .audit i g a n,p =>
    (1-mass g.rate)*f p a +
    avg (fun u => avg fun e => paths s f (n u e) (mark p i (g.factor s u e)))

def scored (k : I → K) (f : O → ℝ) (p : Weights I K) (o : O) := weight p k * f o

theorem factorize (t : Tree I K X O) (x : X) (k : I → K) (f : O → ℝ)
    (p : Weights I K) :
    paths false (scored k f) t p = weight p k * raw x k f t := by
  induction t generalizing p with
  | last o => rfl
  | draw π n ih =>
    rw [paths,raw,← mul_avg]
    simp_rw [ih]
    exact (avg_equiv (π x k) (fun y => weight p k * raw x k f (n y))).symm
  | audit i g a n ih =>
    rw [paths,raw,Gate.swap,mul_add]
    simp_rw [ih,applyMark,← mul_avg]
    unfold scored
    simp_rw [mul_assoc]
    rw [mul_left_comm (1-mass g.rate)]

omit [Fintype I] in
theorem commute {Y : Type} [Fintype Y] (s : Bool) (t : Tree I K X O)
    (f : Y → Weights I K → O → ℝ) (p : Weights I K) :
    avg (fun y => paths s (f y) t p) = paths s (fun q o => avg (fun y => f y q o)) t p := by
  induction t generalizing p with
  | last => rfl
  | draw π n ih =>
    simp only [paths]
    rw [avg_swap]
    simp_rw [ih]
  | audit i g a n ih =>
    simp only [paths,avg_add,mul_avg]
    congr 1
    rw [avg_swap]
    apply avg_ext
    intro u
    rw [avg_swap]
    simp_rw [ih]

variable [Fintype X]
/-- Full joint law against arbitrary continuation tests. The terminal
test may inspect the entire secret key vector and the whole bank. -/
theorem joint (t : Tree I K X O) (f : (I → K) → X → O → ℝ) :
    avg (fun k => avg (fun x => raw x k (f k x) t)) =
    paths false (fun p o => avg (fun k => avg (fun x => weight p k * f k x o))) t unitW := by
  have eq (k : I → K) (x : X) : raw x k (f k x) t = paths false (scored k (f k x)) t unitW := by
    rw [factorize _ x,unitWeight,one_mul]
  simp_rw [eq]
  simp_rw [commute]
  rfl

theorem productLaw (t : Tree I K X O) (a : O → Weights I K) (b : O → X → ℝ) :
    avg (fun k => avg (fun x => raw x k (fun o => weight (a o) k * b o x) t)) =
    paths false (fun p o => (∏ i, avg (fun z => p i z * a o i z)) * avg (b o)) t unitW := by
  rw [joint t (fun k x o => weight (a o) k * b o x)]
  simp_rw [← mul_assoc,independentBank,separate]

end Tree
end PSI.Window42
