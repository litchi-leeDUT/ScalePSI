import Mathlib
/- A frame receiver and its whole-message specification. The trace includes
all consumed frames, including the first malformed one. Stopping cannot
advance a subsequent instruction. No Boolean authorization input. -/
namespace PSI.Wire43
abbrev Bytes := List UInt8
structure Frame where
  header : Bytes
  body : Bytes
structure Need where
  header : Bytes
  len : ℕ
def good (n : Need) (f : Frame) : Bool := f.header == n.header && f.body.length == n.len

/-- None is a refusal, distinct from the empty frame. -/
abbrev Stream := List (Option Frame)
abbrev Result := Stream × Option (Bytes × Stream)

def whole : List Need → Stream → Result
 | [],s => ([],some ([],s))
 | _::_,[] => ([],none)
 | _::_,none::_ => ([none],none)
 | n::ns,some f::s =>
    if good n f then
      let u := whole ns s
      (some f::u.1,u.2.map (fun z => (f.body ++ z.1,z.2)))
    else ([some f],none)

def receiver : List Need → Stream → Bytes → Stream → Result
 | [],s,b,t => (t,some (b,s))
 | _::_,[],_,t => (t,none)
 | _::_,none::_,_,t => (t++[none],none)
 | n::ns,some f::s,b,t =>
    if good n f then receiver ns s (b++f.body) (t++[some f])
    else (t++[some f],none)

theorem reassemble (ns : List Need) (s : Stream) (b : Bytes) (t : Stream) :
    receiver ns s b t = (t++(whole ns s).1,
      (whole ns s).2.map (fun z => (b++z.1,z.2))) := by
  induction ns generalizing s b t with
  | nil => simp [whole,receiver]
  | cons n ns ih =>
    rcases s with _|⟨_|f,s⟩
    · simp [whole,receiver]
    · simp [whole,receiver]
    · by_cases h : good n f
      · rw [receiver,if_pos h,ih,whole,if_pos h]
        cases v : whole ns s with
        | mk u y => cases y <;> simp [v,List.append_assoc]
      · simp [whole,receiver,h]

theorem same (ns : List Need) (s : Stream) : receiver ns s [] [] = whole ns s := by
  rw [reassemble]
  cases v : whole ns s with
  | mk t y => cases y <;> simp

/-- These are local computations, not verdicts supplied over the channel. -/
inductive Code (A : Type) where
  | finish (a : A)
  | expect (frames : List Need) (fail : A) (next : Bytes → Code A)
  | equal (x y : Bytes) (fail : A) (next : Code A)

variable {A : Type}
def run (physical : Bool) : Code A → Stream → Stream × A
 | .finish a,_ => ([],a)
 | .equal x y fail n,s => if x = y then run physical n s else ([],fail)
 | .expect ns fail n,s =>
    let r := if physical then receiver ns s [] [] else whole ns s
    match r.2 with
    | none => (r.1,fail)
    | some (b,w) =>
      let u := run physical (n b) w
      (r.1++u.1,u.2)

theorem refineProgram (p : Code A) (s : Stream) : run true p s = run false p s := by
  induction p generalizing s with
  | finish => rfl
  | equal x y fail next ih => simp only [run,ih]
  | expect ns fail n ih =>
    simp only [run,Bool.false_eq_true,↓reduceIte,same]
    cases (whole ns s).2 with
    | none => rfl
    | some z => simp only [ih]

/-- Last two local confirmations are both necessary. For B the last is
its own completed send. For A the last is its peer's parsed record. -/
def finalPair (first second : List Need) (x y : Bytes) : Code Bool :=
  .expect first false fun a => .equal a x false
    (.expect second false fun b => .equal b y false (.finish true))

theorem releaseIff (a b : List Need) (x y : Bytes) (s : Stream) :
    (run true (finalPair a b x y) s).2 = true ↔
    ∃ r t, (whole a s).2 = some (x,r) ∧ (whole b r).2 = some (y,t) := by
  rw [refineProgram]
  unfold finalPair
  cases ha : (whole a s).2 with
  | none => simp [run,ha]
  | some z =>
    rcases z with ⟨v,r⟩
    by_cases hv : v = x
    · subst v
      cases hb : (whole b r).2 with
      | none => simp [run,ha,hb]
      | some u =>
        rcases u with ⟨w,t⟩
        by_cases hw : w=y <;> simp [run,ha,hb,hw]
    · simp [run,ha,hv]

end PSI.Wire43
