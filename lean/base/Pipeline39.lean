import Online39
import Layout39

noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {D K I L S Q R : Type} [Field K] [Fintype K]

abbrev Tail (D K I L S Q R : Type) := S → End D K I L S Q R

structure Segment (hc : Fintype.card K = 2^128) (D I L S Q R : Type)
    (a b : Bool) (δ : ℝ) where
  apply : Tail D K I L S Q R → Tail D K I L S Q R
  cert : ∀ {ε : ℝ} (next : Tail D K I L S Q R),
    (∀ s, Derives hc b ε (next s)) → ∀ s, Derives hc a (δ+ε) (apply next s)

variable {hc : Fintype.card K = 2^128} {a b c : Bool} {δ η : ℝ}

def together (x : Segment hc D I L S Q R a b δ) (y : Segment hc D I L S Q R b c η) :
    Segment hc D I L S Q R a c (δ+η) where
  apply n := x.apply (y.apply n)
  cert n h s := by rw [add_assoc]; exact x.cert _ (y.cert n h) s

def retariff (x : Segment hc D I L S Q R a b δ) (h : δ ≤ η) :
    Segment hc D I L S Q R a b η where
  apply := x.apply
  cert n hn s := .weaken (x.cert n hn s) (add_le_add h le_rfl)

structure Block (K S Q R : Type) where
  pass : S → K → K → ℝ
  legal : ∀ s t, Safe (pass s t)
  stop : S → K × K → S × (Q → R)
  reply : S → K × K → S

def group (hc : Fintype.card K = 2^128) (a : Bool) (p : Block K S Q R) :
    Segment hc D I L S Q R a a toll where
  apply n s := step (double hc a (p.pass s) (p.legal s) (aborted ∘ p.stop s)) (n ∘ p.reply s)
  cert _ h _ := .pair _ _ _ _ (fun _ => h _)

structure Shift (K S Q R : Type) [Field K] where
  V : Type
  B : Type
  [fv : Fintype V]
  [av : AddCommGroup V]
  [modV : Module K V]
  [fb : Fintype B]
  [db : DecidableEq B]
  weight : S → K → ℝ
  safe : ∀ s, Safe (weight s)
  test : S → V → B
  target : S → V → B
  stop : S → K → V × V → S × (Q → R)
  reply : S → V × V → S
attribute [instance] Shift.fv Shift.av Shift.modV Shift.fb Shift.db

def aux (hc : Fintype.card K = 2^128) (a : Bool) (p : Shift K S Q R) :
    Segment hc D I L S Q R a a toll where
  apply n s := step (fresh a (oldShift hc _ (p.safe s) (p.test s) (p.target s)
    (fun k => aborted ∘ p.stop s k))) (n ∘ p.reply s)
  cert _ h _ := .auxiliary _ _ _ _ _ _ (fun _ => h _)

def mainA (hc : Fintype.card K = 2^128) (p : Shift K S Q R) :
    Segment hc D I L S Q R true false toll where
  apply n s := step (oldShift hc _ (p.safe s) (p.test s) (p.target s)
    (fun k => aborted ∘ p.stop s k)) (n ∘ p.reply s)
  cert _ h _ := .mainA _ _ _ _ _ _ (fun _ => h _)

structure Project (K S Q R : Type) [Field K] [Fintype K] where
  U : Type
  X : Type
  T : Type
  J : Type
  [fu : Fintype U]
  [nu : Nonempty U]
  [ax : AddCommGroup X]
  [fx : Fintype X]
  [at' : AddCommGroup T]
  [ft : Fintype T]
  [aj : AddCommGroup J]
  [fj : Fintype J]
  P : U → J →+ X
  g : U → T →+ J
  pack : U → X × T ≃ J
  law : ∀ u x t, P u (pack u (x,t)) = x
  valid : PSI.Valid P g (1/(Fintype.card K : ℝ)) (1/(Fintype.card K : ℝ)^65)
  cols : Fintype.card T = (Fintype.card K)^234496
  keep : Fintype.card X = (Fintype.card K)^15359488
  raw : Fintype.card J = (Fintype.card K)^15593984
  F : S → J →+ J
  target : S → U → X
  stop : S → U × J → S × (Q → R)
  reply : S → U × X → S
attribute [instance] Project.fu Project.nu Project.ax Project.fx Project.at'
  Project.ft Project.aj Project.fj

lemma projectionFee (hc : Fintype.card K = 2^128) :
    1/(Fintype.card K : ℝ)/2 + 1/(Fintype.card K : ℝ)^65 ≤ toll := by
  have h : (1:ℝ) / (Fintype.card K : ℝ)^65 ≤ 1 / (Fintype.card K : ℝ) :=
    one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (by rw [hc]; norm_num) (by decide))
  refine (add_le_add le_rfl h).trans ?_
  rw [hc]
  norm_num [toll]

def mainB (hc : Fintype.card K = 2^128) (p : Project K S Q R) :
    Segment hc D I L S Q R true true toll where
  apply n s := step (bob true p.P p.g p.valid (by positivity) (by positivity)
    (p.F s) (p.target s) p.pack p.law (aborted ∘ p.stop s)) (n ∘ p.reply s)
  cert n h s := .weaken (.mainB _ _ _ _ _ _ _ _ _ _ _ (fun _ => h _))
      (add_le_add (projectionFee hc) le_rfl)

theorem gradeNonneg {ε : ℝ} {P : Type} {e : G D K S P Q R}
    (h : Derives hc a ε e) : 0 ≤ ε := by
  induction h with
  | finish => exact le_rfl
  | weaken _ hw ih => exact ih.trans hw
  | mask _ _ _ ih => exact ih (Classical.arbitrary _)
  | first _ _ _ _ _ _ _ _ ih => exact add_nonneg (by positivity) ih
  | pair _ _ _ _ _ ih => exact add_nonneg (by unfold toll; positivity) (ih (Classical.arbitrary _))
  | auxiliary _ _ _ _ _ _ _ ih => exact add_nonneg (by unfold toll; positivity) (ih (Classical.arbitrary _))
  | mainA _ _ _ _ _ _ _ ih => exact add_nonneg (by unfold toll; positivity) (ih (Classical.arbitrary _))
  | mainB _ _ _ hd he _ _ _ _ _ _ _ ih => exact add_nonneg (by positivity) (ih (Classical.arbitrary _))

/- Slot numbers are absolute. A normal flight has a private draw,
   a refusal or a checked continuation. Malformed transcripts end where
   they first become invalid. No prefix can tail-call after a halt. -/
structure Ordinary (D K I L S Q R : Type) [Field K] where
  flight : ℕ → S → Flight D K S I L Q R
  table : S → Q → R

def emit (hc : Fintype.card K = 2^128) (a : Bool) (p : Ordinary D K I L S Q R) (j : ℕ) :
    Segment hc D I L S Q R a a (fee K) where
  apply n s :=
    let t := p.flight j s
    draw t.mask (fun x => match t.process x with
      | .go y => n y
      | .halt y => leaf (.halt y,p.table y)
      | .reject y out P _ _ esc => exceptional (root out P) esc (leaf (.halt y,p.table y)))
  cert := by
    intro ε n hn s
    have nonneg : 0 ≤ ε := by
      -- The suffix may be uninhabited in D. Use the derivation's grade instead.
      exact gradeNonneg (hn s)
    have hfee : 0 ≤ fee K := by unfold fee; positivity
    apply Derives.mask
    intro x
    cases (p.flight j s).process x with
    | go y => exact .weaken (hn y) (le_add_of_nonneg_left hfee)
    | halt y => exact .weaken (.finish _ _) (add_nonneg hfee nonneg)
    | reject y out P nz sz esc =>
      exact .weaken (.first out P (2^41) nz sz _ _ (.finish _ _)) (by
        rw [add_zero]; exact le_add_of_nonneg_right nonneg)

end PSI.Cut39
