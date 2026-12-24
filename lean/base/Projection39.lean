import Layers39
import Blocks

noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {K A R U X T : Type} [Field K] [Fintype K]
  [Fintype U] [Nonempty U] [AddCommGroup X] [Fintype X]
  [AddCommGroup R] [Fintype R] [AddCommGroup T] [Fintype T]
  {δ ε : ℝ}

def ticket (P : U → R →+ X) (F : R →+ R) (d : U → X) (y : U × R) :=
  one (P y.1 (F y.2)) (d y.1)

omit [Fintype U] [Nonempty U] [Fintype R] [Fintype X] in
lemma ticket_safe (P : U → R →+ X) (F : R →+ R) (d : U → X) :
    Safe (ticket P F d) := by
  intro y
  simp only [ticket,one,UnitScore,Set.mem_Icc]
  split <;> norm_num

def projected (P : U → R →+ X) (F : R →+ R) (d : U → X)
    (pack : U → X × T ≃ R) (y : U × X) :=
  avg fun t => ticket P F d (y.1,pack y.1 (y.2,t))

omit [Nonempty U] [AddCommGroup T] in
lemma fiber (P : U → R →+ X) (F : R →+ R) (d : U → X)
    (pack : U → X × T ≃ R) (hp : ∀ u x t, P u (pack u (x,t)) = x)
    (z : U × X → ℝ) :
    avg (fun y => projected P F d pack y * z y) =
    avg (fun u => avg (fun r => ticket P F d (u,r) * z (u,P u r))) := by
  rw [splitPair]
  apply avg_ext
  intro u
  rw [← avg_equiv (pack u) (fun r => ticket P F d (u,r) * z (u,P u r)), splitPair]
  apply avg_ext
  intro x
  simp only [hp,projected,avg_mul]

omit [Nonempty U] [AddCommGroup T] in
lemma total (P : U → R →+ X) (F : R →+ R) (d : U → X)
    (pack : U → X × T ≃ R) (hp : ∀ u x t, P u (pack u (x,t)) = x) :
    avg (projected P F d pack) = avg (ticket P F d) := by
  have h := fiber P F d pack hp (fun _ => 1)
  rw [splitPair (ticket P F d)]
  simpa using h

def reduced (P : U → R →+ X) (F : R →+ R) (d : U → X) (y : U × X) :=
  avg fun r => ticket P F d (y.1,r)

omit [Nonempty U] in
lemma totalReduced (P : U → R →+ X) (F : R →+ R) (d : U → X) :
    avg (reduced P F d) = avg (ticket P F d) := by
  rw [splitPair,splitPair (ticket P F d)]
  simp only [reduced,avg_const]

def bob (pre : Bool) (P : U → R →+ X) (g : U → T →+ R)
    (ok : PSI.Valid P g δ ε) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (F : R →+ R) (d : U → X) (pack : U → X × T ≃ R)
    (hp : ∀ u x t, P u (pack u (x,t)) = x) (stop : U × R → A) :
    Layer K A (U × X) pre pre (δ/2+ε) where
  pass _ _ := projected P F d pack
  ref := reduced P F d
  kill _ := rej (ticket P F d) stop
  valid _ _ y := Sim.unit_avg _ (fun _ => ticket_safe P F d _)
  validRef y := Sim.unit_avg _ (fun _ => ticket_safe P F d _)
  causal h := ⟨h,fun _ _ _ => rfl⟩
  massR _ _ h hh := by
    rw [total P F d pack hp]
    exact rej_bound _ (ticket_safe P F d) _ h hh
  massI h hh := by
    rw [avg_const,totalReduced]
    exact rej_bound _ (ticket_safe P F d) _ h hh
  centeredKill _ _ _ := by rw [avg_const]
  score _ h hh := by
    rw [avg_const,fiber P F d pack hp h,splitPair (fun y => reduced P F d y * h y)]
    simp only [reduced,mul_avg]
    exact bob_games P g ok hd he F d (fun u x => h (u,x)) (fun _ _ => hh _)
  independent _ _ _ _ := rfl

/- Structural existence for every list of column heights. The proof uses
   induction over the list, not reduction of a 234496-fold product. -/
def HasLayout (K : Type) [Field K] [Fintype K] (m n c : ℕ) : Prop :=
  ∃ (U X T R : Type) (_ : Fintype U) (_ : Nonempty U)
    (_ : AddCommGroup X) (_ : Fintype X)
    (_ : AddCommGroup T) (_ : Fintype T)
    (_ : AddCommGroup R) (_ : Fintype R)
    (P : U → R →+ X) (g : U → T →+ R) (pack : U → X × T ≃ R),
    (∀ u x t, P u (pack u (x,t)) = x) ∧
    PSI.Valid P g (1 / (Fintype.card K : ℝ)) (1 / (Fintype.card K : ℝ)^65) ∧
    Fintype.card X = (Fintype.card K)^m ∧ Fintype.card T = (Fintype.card K)^n ∧
    Fintype.card R = (Fintype.card K)^c
end PSI.Cut39
