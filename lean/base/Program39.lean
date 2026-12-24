import Projection39
import Guard39

/- A derivation is a closed grammar. No constructor accepts a bound between
the whole real distribution and a proposed common distribution. -/
noncomputable section
namespace PSI.Cut39
open scoped Classical
open Polynomial
variable {D K S P Q R : Type} [Field K] [Fintype K]

abbrev Result (S P Q R : Type) := Bare S P × (Q → R)
abbrev G (D K S P Q R : Type) := Sem D K (Result S P Q R)

def aborted (s : S × (Q → R)) : Result S P Q R := (.halt s.1,s.2)

/- K is the scalar field, D the honest input, S the stopped observation
and P a live reference record. The state, history and all previous choices
can be captured by any of the continuation functions below. -/
inductive Derives (hc : Fintype.card K = 2^128) :
    Bool → ℝ → G D K S P Q R → Prop where
  | finish (a : Bool) (x : Result S P Q R) : Derives hc a 0 (leaf x)
  | weaken {a ε δ e} : Derives hc a ε e → ε ≤ δ → Derives hc a δ e
  | mask {a ε} {X : Type} [Fintype X] [Nonempty X]
      (π : D → K → K → Equiv.Perm X) (n : X → G D K S P Q R)
      (sub : ∀ x, Derives hc a ε (n x)) : Derives hc a ε (draw π n)
  | first {a ε} (out : Bool) (p : D → K[X]) (b : ℕ)
      (nz : ∀ d, p d ≠ 0) (sz : ∀ d, (p d).natDegree ≤ b)
      (escape next : G D K S P Q R) (sub : Derives hc a ε next) :
      Derives hc a (b / (Fintype.card K : ℝ) + ε) (exceptional (root out p) escape next)
  | pair {a ε} (s : K → K → ℝ) (hs : ∀ t, Safe (s t))
      (stop : K × K → S × (Q → R)) (n : K × K → G D K S P Q R)
      (sub : ∀ x, Derives hc a ε (n x)) :
      Derives hc a (toll + ε) (step (double hc a s hs (aborted ∘ stop)) n)
  | auxiliary {a ε} {V B : Type} [Fintype V] [AddCommGroup V] [Module K V] [Fintype B]
      [DecidableEq B] (wt : K → ℝ) (hw : Safe wt) (f d : V → B)
      (stop : K → V × V → S × (Q → R)) (n : V × V → G D K S P Q R)
      (sub : ∀ x, Derives hc a ε (n x)) :
      Derives hc a (toll + ε)
        (step (fresh a (oldShift hc wt hw f d (fun t => aborted ∘ stop t))) n)
  | mainA {ε} {V B : Type} [Fintype V] [AddCommGroup V] [Module K V] [Fintype B]
      [DecidableEq B] (wt : K → ℝ) (hw : Safe wt) (f d : V → B)
      (stop : K → V × V → S × (Q → R)) (n : V × V → G D K S P Q R)
      (sub : ∀ x, Derives hc false ε (n x)) :
      Derives hc true (toll + ε) (step (oldShift hc wt hw f d (fun t => aborted ∘ stop t)) n)
  | mainB {a ε δ η} {U X T J : Type} [Fintype U] [Nonempty U]
      [AddCommGroup X] [Fintype X] [AddCommGroup T] [Fintype T] [AddCommGroup J] [Fintype J]
      (L : U → J →+ X) (g : U → T →+ J) (ok : PSI.Valid L g δ η)
      (hd : 0 ≤ δ) (he : 0 ≤ η) (F : J →+ J) (d : U → X)
      (pack : U → X × T ≃ J) (hp : ∀ u x t, L u (pack u (x,t)) = x)
      (stop : U × J → S × (Q → R)) (n : U × X → G D K S P Q R)
      (sub : ∀ x, Derives hc a ε (n x)) :
      Derives hc a (δ/2 + η + ε) (step (bob a L g ok hd he F d pack hp (aborted ∘ stop)) n)

variable {hc : Fintype.card K = 2^128} {a : Bool} {ε : ℝ} {e : G D K S P Q R}
theorem derive (p : Derives hc a ε e) : Valid a ε e := by
  induction p with
  | finish => exact leafValid _ _
  | weaken _ h ih => exact fun d f hf z hz => (ih d f hf z hz).trans h
  | mask π n _ ih => exact drawValid π n ih
  | first out p b nz sz escape next _ ih => exact guardValid out p b nz sz escape next ih
  | pair _ _ _ n _ ih => exact stepValid _ n ih
  | auxiliary _ _ _ _ _ n _ ih => exact stepValid _ n ih
  | mainA _ _ _ _ _ n _ ih => exact stepValid _ n ih
  | mainB _ _ _ _ _ _ _ _ _ _ n _ ih => exact stepValid _ n ih

/-- There is ONE common kernel e.core, for every D, and every adaptive
observation rule. Its tape is private. On stop the observer gets no key. -/
theorem jointCut (p : Derives hc a ε e) (d : D)
    (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) :
    |scoreReal e d (post run) - scoreCore e (post run)| ≤ ε :=
  postCut e (derive p) run h d

/-- The two fresh-key experiments are not required to use the same path. -/
theorem jointTransfer (p : Derives hc a ε e) (d d' : D)
    (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ)
    (h : ∀ x t, UnitScore (Sim.evaluate t (run x))) :
    |scoreReal e d (post run) -
      avg (fun v => scoreReal e d' (fun _ => post run v))| ≤ 2*ε := by
  have h₁ := jointCut p d run h
  have h₂ := Sim.avg_gap (fun v => scoreReal e d' (fun _ => post run v))
      (fun v => scoreCore e (fun _ => post run v)) ε
      (fun _ => cut e (derive p) d' _ (fun _ _ => h _ _))
  have hcore : avg (fun v => scoreCore e (fun _ => post run v)) = scoreCore e (post run) := by
    simp [scoreCore]
  rw [hcore,abs_sub_comm] at h₂
  rw [two_mul]
  exact (abs_sub_le _ (scoreCore e (post run)) _).trans (add_le_add h₁ h₂)
end PSI.Cut39
