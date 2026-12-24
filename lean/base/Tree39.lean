import Mass39
import Testing

/- Continuation semantics for an adaptive prefix.
   Only the true evaluator has the hidden D,w,k. The common evaluator has none.
   True in the phase index means "before spending the unique old-key shift". -/
noncomputable section
namespace PSI.Cut39
open Polynomial
open scoped Classical
variable {D K A Y : Type} [Field K] [Fintype K]

def Safe {B : Type} (f : B → ℝ) := ∀ x, UnitScore (f x)
lemma coin (a b p : ℝ) (ha : UnitScore a) (hb : UnitScore b) (hp : UnitScore p) :
    UnitScore (p*a+(1-p)*b) := by
  constructor
  · exact add_nonneg (mul_nonneg hp.1 ha.1) (mul_nonneg (sub_nonneg.mpr hp.2) hb.1)
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 hp.1,
      mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hp.2)]

structure Sem (D K A : Type) where
  real : D → K → K → (A → ℝ) → ℝ
  core : (A → ℝ) → ℝ
  realUnit : ∀ d w k f, Safe f → UnitScore (real d w k f)
  coreUnit : ∀ f, Safe f → UnitScore (core f)

def Test (pre : Bool) (p : K → K → ℝ) :=
  (∀ w k, |p w k| ≤ 1) ∧ (pre = true → ∀ w k, p w k = p w 0)

def Valid (pre : Bool) (ε : ℝ) (G : Sem D K A) :=
  ∀ (d : D) (f : K → A → ℝ), (∀ w, Safe (f w)) →
  ∀ p : K → K → ℝ, Test pre p →
    |avg (fun w => avg (fun k => p w k * (G.real d w k (f w) - G.core (f w))))| ≤ ε

def leaf (x : A) : Sem D K A where
  real := fun _ _ _ f => f x
  core := fun f => f x
  realUnit := fun _ _ _ _ h => h x
  coreUnit := fun _ h => h x

lemma leafValid (pre : Bool) (x : A) : Valid pre 0 (leaf (D:=D) (K:=K) x) := by
  intro d f hf p hp
  simp [leaf]

variable [Fintype Y] [Nonempty Y]

def draw (e : D → K → K → Equiv.Perm Y) (next : Y → Sem D K A) : Sem D K A where
  real d w k f := avg (fun x => (next (e d w k x)).real d w k f)
  core f := avg (fun y => (next y).core f)
  realUnit d w k f h := Sim.unit_avg _ (fun _ => Sem.realUnit _ d w k f h)
  coreUnit f h := Sim.unit_avg _ (fun _ => Sem.coreUnit _ f h)

lemma avg3 {B C F : Type} [Fintype B] [Fintype C] [Fintype F] (r : B → C → F → ℝ) :
    avg (fun b => avg (fun c => avg (r b c))) =
    avg (fun z => avg (fun b => avg (fun c => r b c z))) := by
  simp_rw [avg_swap (r _)]
  rw [avg_swap]

lemma drawValid {pre : Bool} {ε : ℝ} (e : D → K → K → Equiv.Perm Y)
    (next : Y → Sem D K A) (hn : ∀ y, Valid pre ε (next y)) :
    Valid pre ε (draw e next) := by
  intro d f hf p hp
  have he (w k : K) : (draw e next).real d w k (f w) =
      avg (fun y => (next y).real d w k (f w)) :=
    avg_equiv (e d w k) (fun y => (next y).real d w k (f w))
  simp_rw [he,show ∀ w, (draw e next).core (f w) =
      avg (fun y => (next y).core (f w)) from fun _ => rfl,← avg_sub,← mul_avg]
  rw [avg3]
  exact (avg_abs_le _).trans ((avg_mono (fun y => hn y d f hf p hp)).trans
    (le_of_eq (avg_const _)))

/-- Local survival densities. kill k F is the unnormalised score of the
    already stopped transcript, which may still allow oracle queries. -/
structure Layer (K A Y : Type) [Field K] [Fintype K] [Fintype Y]
    (before after : Bool) (δ : ℝ) where
  pass : K → K → Y → ℝ
  ref : Y → ℝ
  kill : K → (A → ℝ) → ℝ
  valid : ∀ w k y, UnitScore (pass w k y)
  validRef : Safe ref
  causal : after = true → before = true ∧ ∀ w k y, pass w k y = pass w 0 y
  massR : ∀ w k f, Safe f → 0 ≤ kill k f ∧ kill k f + avg (pass w k) ≤ 1
  massI : ∀ f, Safe f → 0 ≤ avg (fun k => kill k f) ∧ avg (fun k => kill k f) + avg ref ≤ 1
  centeredKill : before = false → ∀ k f, kill k f = avg (fun t => kill t f)
  score : ∀ w h, Safe h →
    |avg (fun k => avg (fun y => pass w k y * h y)) -
     avg (fun y => ref y * h y)| ≤ δ
  independent : before = false → ∀ w k y, pass w k y = pass w 0 y

variable {a b : Bool} {δ ε : ℝ}

omit [Nonempty Y] in
lemma survival (r s : Y → ℝ) (l : ℝ) (hr : Safe r) (hs : Safe s)
    (hl : 0 ≤ l ∧ l + avg r ≤ 1) :
    UnitScore (l + avg (fun y => r y * s y)) := by
  constructor
  · exact add_nonneg hl.1 (avg_nonneg fun y => mul_nonneg (hr y).1 (hs y).1)
  · exact le_trans (add_le_add le_rfl (avg_mono fun y =>
      mul_le_of_le_one_right (hr y).1 (hs y).2)) hl.2

def step (L : Layer K A Y a b δ) (next : Y → Sem D K A) : Sem D K A where
  real d w k f := L.kill k f + avg (fun y => L.pass w k y * (next y).real d w k f)
  core f := avg (fun k => L.kill k f) + avg (fun y => L.ref y * (next y).core f)
  realUnit d w k f h := survival _ _ _ (L.valid w k) (fun y => (next y).realUnit d w k f h)
    (L.massR w k f h)
  coreUnit f h := survival _ _ _ L.validRef (fun y => (next y).coreUnit f h) (L.massI f h)

omit [Nonempty Y] in
lemma layerGap (L : Layer K A Y a b δ) (p : K → K → ℝ) (hp : Test a p)
    (w : K) (f : A → ℝ) (h : Y → ℝ) (hh : Safe h) :
    |avg (fun k => p w k * ((L.kill k f + avg (fun y => L.pass w k y * h y)) -
      (avg (fun t => L.kill t f) + avg (fun y => L.ref y * h y))))| ≤ δ := by
  by_cases ha : a = true
  · simp_rw [hp.2 ha, mul_avg, avg_sub, avg_add,avg_const,add_sub_add_left_eq_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1 w 0)).trans (L.score w h hh)
  · have h0 : a = false := Bool.eq_false_iff.mpr ha
    have bound := L.score w h hh
    have fix (k : K) : avg (fun y => L.pass w k y * h y) = avg (fun y => L.pass w 0 y * h y) :=
      avg_ext fun y => by rw [L.independent h0 w k y]
    have r (k : K) :
        |p w k * ((L.kill k f + avg (fun y => L.pass w k y * h y)) -
         (avg (fun t => L.kill t f) + avg (fun y => L.ref y * h y)))| ≤ δ := by
      rw [L.centeredKill h0, add_sub_add_left_eq_sub,abs_mul,fix k]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hp.1 w k)).trans ?_
      rw [show avg (fun k => avg (fun y => L.pass w k y * h y)) =
          avg (fun y => L.pass w 0 y * h y) from (avg_ext fix).trans (avg_const _)] at bound
      exact bound
    exact (avg_abs_le _).trans ((avg_mono r).trans (le_of_eq (avg_const _)))

theorem stepValid (L : Layer K A Y a b δ) (next : Y → Sem D K A)
    (hn : ∀ y, Valid b ε (next y)) : Valid a (δ + ε) (step L next) := by
  intro d f hf p hp
  let B (w k : K) := L.kill k (f w) + avg (fun y => L.pass w k y * (next y).core (f w))
  let J (w k : K) := p w k * (B w k - (step L next).core (f w))
  let R (w k : K) (y : Y) :=
    p w k * L.pass w k y * ((next y).real d w k (f w) - (next y).core (f w))
  have decomp (w k : K) :
      p w k * ((step L next).real d w k (f w) - (step L next).core (f w)) =
      J w k + avg (R w k) := by
    unfold J B R
    have e (y : Y) : p w k * L.pass w k y * ((next y).real d w k (f w) - (next y).core (f w)) =
        p w k * (L.pass w k y * (next y).real d w k (f w) - L.pass w k y * (next y).core (f w)) := by ring
    simp_rw [e,mul_avg,avg_sub]
    simp only [step]
    ring
  have pt (y : Y) : Test b (fun w k => p w k * L.pass w k y) := by
    constructor
    · intro w k
      rw [abs_mul, abs_of_nonneg (L.valid w k y).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (L.valid w k y).2).trans (hp.1 w k)
    · intro hb w k
      dsimp only
      rw [hp.2 (L.causal hb).1 w k,(L.causal hb).2 w k]
  have hj (w : K) : |avg (J w)| ≤ δ :=
    layerGap L p hp w (f w) (fun y => (next y).core (f w)) (fun y => (next y).coreUnit _ (hf w))
  have hr (y : Y) : |avg (fun w => avg (fun k => R w k y))| ≤ ε :=
    hn y d f hf _ (pt y)
  simp_rw [decomp,avg_add]
  rw [avg3 R]
  exact (abs_add_le _ _).trans (add_le_add
    ((avg_abs_le _).trans ((avg_mono hj).trans (le_of_eq (avg_const _))))
    ((avg_abs_le _).trans ((avg_mono hr).trans (le_of_eq (avg_const _)))))

end PSI.Cut39
