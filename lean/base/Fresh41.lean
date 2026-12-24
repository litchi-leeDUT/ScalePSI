import Close41

noncomputable section
namespace PSI.Reduction41
open Cut39
open scoped Classical
open Sim

variable {A W S X : Type} [Fintype A] [Fintype W] [Nonempty W]

/-- The queried prefix can choose the next address and target adaptively.
A live test is charged only on the first read of the indicated address. -/
def late (p : Query A W (A × W)) (t : A → W) :=
  let z := evaluate t p
  if z.1 ∉ logOf t p ∧ z.2 = t z.1 then (1:ℝ) else 0

theorem lateOne (p : Query A W (A × W)) :
    avg (late p) ≤ 1 / (Fintype.card W : ℝ) := by
  let e := (swap_involution p Prod.fst).toPerm
  let view := fun r : (A → W) × W => late p r.1
  have eq : avg (late p) =
      avg (fun t => avg (fun w => view (swapAt p Prod.fst (t,w)))) := by
    rw [← avg_prod (fun t w => view (swapAt p Prod.fst (t,w)))]
    change _ = avg (fun r => view (e r))
    rw [avg_equiv e]
    unfold view
    rw [avg_prod (fun t (_ : W) => late p t)]
    simp
  rw [eq]
  refine le_trans (avg_mono ?_) (avg_const (A := A → W) (1 / (Fintype.card W : ℝ))).le
  intro t
  by_cases hit : (evaluate t p).1 ∈ logOf t p
  · simp only [view,swapAt,if_pos hit,late,hit,not_true_eq_false,false_and,↓reduceIte,avg_const]
    positivity
  · rw [← avg_same (evaluate t p).2 1]
    apply avg_mono
    intro w
    have hr := fresh_replay p t _ w hit
    simp [view,swapAt,hit,late,hr.1,hr.2]

def charged (ps : List (Query A W (A × W))) (t : A → W) :=
  if ∃ p ∈ ps, late p t = 1 then (1:ℝ) else 0

/-- Includes the final internal hash check as an attempt. -/
theorem lateLog (ps : List (Query A W (A × W))) :
    avg (charged ps) ≤ ps.length / (Fintype.card W : ℝ) := by
  induction ps with
  | nil => unfold charged; simp
  | cons p ps ih =>
    have h := add_le_add (lateOne p) ih
    rw [← avg_add,← add_div,add_comm (1:ℝ)] at h
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    refine le_trans (avg_mono ?_) h
    intro t
    have h0 : late p t = 0 ∨ late p t = 1 := by simp only [late]; split <;> simp
    have hc : (∃ r ∈ p::ps, late r t = 1) ↔ late p t = 1 ∨ ∃ r ∈ ps, late r t = 1 := by simp
    unfold charged
    simp only [hc]
    rcases h0 with h0|h0 <;> by_cases g : ∃ r ∈ ps, late r t = 1 <;> simp [h0,g]

/-- One vector-valued table cell, with unchanged history on a prior hit.
S can hold any transcript obtained before the seed is opened. -/
def guarded (p : Query A W S) (addr : S → A) (stop : S → (A → W) → ℝ)
    (obs : S → (A → W) → W → ℝ) :=
  avg (fun t => avg (fun w =>
    let s := evaluate t p
    if addr s ∈ logOf t p then stop s t else obs s (putAt t (addr s) w) w))

theorem atomic (p : Query A W S) (addr : S → A) (stop : S → (A → W) → ℝ)
    (obs : S → (A → W) → W → ℝ)
    (hs : ∀ s t, UnitScore (stop s t)) (ho : ∀ s t w, UnitScore (obs s t w)) :
    |Sim.score p addr obs - guarded p addr stop obs| ≤ avg (Sim.prior p addr) := by
  let view := fun r : (A → W) × W =>
    obs (evaluate r.1 p) r.1 (r.1 (addr (evaluate r.1 p)))
  let e := (swap_involution p addr).toPerm
  have he : Sim.score p addr obs = avg (fun t => avg (fun w => view (swapAt p addr (t,w)))) := by
    rw [← avg_prod (fun t w => view (swapAt p addr (t,w)))]
    change _ = avg (fun r => view (e r))
    rw [avg_equiv e]
    unfold view Sim.score
    rw [avg_prod (fun t (_ : W) => obs (evaluate t p) t (t (addr (evaluate t p))))]
    simp only [avg_const]
  rw [he,guarded,← avg_sub]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro t
  rw [← avg_sub,← avg_const (A:=W) (Sim.prior p addr t)]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro w
  by_cases hit : addr (evaluate t p) ∈ logOf t p
  · simp only [Sim.prior,view,swapAt,if_pos hit]
    have a := ho (evaluate t p) t (t (addr (evaluate t p)))
    have b := hs (evaluate t p) t
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2]
  · have hh := fresh_replay p t _ w hit
    simp only [Sim.prior,view,swapAt,if_neg hit,hh.1,hh.2,read_put,sub_self,abs_zero,le_refl]

theorem vectorProgram [Fintype X] [Nonempty X] (p : Query A W S) (addr : S → X → A)
    (inj : ∀ s, Function.Injective (addr s)) (q : ℕ)
    (limit : ∀ t, (logOf t p).length ≤ q) (stop : X → S → (A → W) → ℝ)
    (obs : X → S → (A → W) → W → ℝ)
    (hs : ∀ x s t, UnitScore (stop x s t)) (ho : ∀ x s t w, UnitScore (obs x s t w)) :
    |avg (fun x => Sim.score p (fun s => addr s x) (obs x)) -
      avg (fun x => guarded p (fun s => addr s x) (stop x) (obs x))| ≤
        q / (Fintype.card X : ℝ) := by
  rw [← avg_sub]
  exact (avg_abs_le _).trans ((avg_mono (fun x =>
    atomic p (fun s => addr s x) (stop x) (obs x) (hs x) (ho x))).trans
    (hidden_address p addr inj q limit))

end PSI.Reduction41
