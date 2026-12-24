import Smooth42
import Issuer42

noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical
variable {I K X O : Type} [Field K] [Fintype K] [Fintype I]

def flat (j : I) (p : Weights I K) := ∀ a b, p j a = p j b
omit [Fintype I] in
lemma staysFlat {p : Weights I K} {j : I} (h : flat j p)
    (i : I) (g : Gate K) (use : i = j → g.risk = 1) (u e : K) :
    flat j (mark p i (g.factor true u e)) := by
  intro a b
  unfold mark
  rw [h a b]
  by_cases eq : j = i
  · simp [Gate.factor,use eq.symm]
  · simp [eq]

/-- If the marked coordinate is constant, replace the comparator's
copy by a fresh independent key, keeping all other coordinates. -/
theorem freshKey {j : I} {p : Weights I K} (h : flat j p)
    (f : (I → K) → ℝ) :
    avg (fun k => weight p k * f k) =
    avg (fun k => weight p k * avg (fun t => f (Function.update k j t))) := by
  let flip : (I → K) × K → (I → K) × K := fun z => (Function.update z.1 j z.2,z.1 j)
  have inv : Function.Involutive flip := by
    rintro ⟨k,t⟩
    simp [flip]
  have eq (k : I → K) (t : K) : weight p (Function.update k j t) = weight p k := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases u : i = j
    · subst i; exact h _ _
    · simp [Function.update,u]
  have y := avg_equiv inv.toPerm (fun z => weight p z.1 * f z.1)
  change avg (fun z : (I → K) × K => weight p (Function.update z.1 j z.2) *
    f (Function.update z.1 j z.2)) = _ at y
  simp_rw [eq] at y
  rw [avg_prod (fun k t => weight p k * f (Function.update k j t)),
      avg_prod (fun k (_ : K) => weight p k * f k)] at y
  simp_rw [avg_const,mul_avg] at y
  exact y.symm

namespace Tree
/-- Static scope property. No single group may use the released key. -/
inductive Protected (j : I) : Tree I K X O → Prop
  | last (o) : Protected j (.last o)
  | draw {Y : Type} [Fintype Y] [Nonempty Y] (π : X → (I → K) → Equiv.Perm Y)
      (n : Y → Tree I K X O) (h : ∀ y, Protected j (n y)) :
      Protected j (.draw π n)
  | audit (i : I) (g : Gate K) (a : O) (n : K → K → Tree I K X O)
      (use : i = j → g.risk = 1) (h : ∀ u e, Protected j (n u e)) : Protected j (.audit i g a n)

omit [Fintype I] in
lemma respect {j : I} {t : Tree I K X O} (safe : Protected j t)
    (f g : Weights I K → O → ℝ) (equal : ∀ w, flat j w → ∀ o, f w o = g w o)
    {p : Weights I K} (h : flat j p) :
    paths true f t p = paths true g t p := by
  induction safe generalizing p with
  | last o => exact equal p h o
  | draw π n _ ih =>
    simp only [paths]
    exact avg_ext fun y => ih y h
  | audit i q a n use _ ih =>
    simp only [paths,equal p h a]
    congr 1
    exact avg_ext fun u => avg_ext fun e => ih u e (staysFlat h i q use u e)

variable [Fintype X] [Nonempty X]
theorem release (hc : Fintype.card K = 2^128) {j : I}
    {t : Tree I K X O} {m : ℕ} (budget : Budget t m) (safe : Protected j t)
    (f : (I → K) → X → O → ℝ) (hf : ∀ k x o, UnitScore (f k x o)) :
    |avg (fun k => avg (fun x => raw x k (f k x) t)) -
    paths true (fun p o => avg (fun k => weight p k *
      avg (fun v => avg (fun x => f (Function.update k j v) x o)))) t unitW|
      ≤ m*toll := by
  have h := jointSmooth hc budget f hf
  refine le_trans (le_of_eq ?_) h
  congr 2
  apply respect safe
  · intro w hw o
    simp_rw [mul_avg]
    exact (freshKey hw (fun k => avg fun x => f k x o)).symm
  · exact fun _ _ => rfl

end Tree
end PSI.Window42
