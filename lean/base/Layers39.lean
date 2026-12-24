import Tree39

noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {K D A Y V : Type} [Field K] [Fintype K]
variable [Fintype Y] [Nonempty Y]

lemma ud (t : ℝ) (ht : UnitScore t) : UnitScore (1-t) :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

def rej (r : Y → ℝ) (hist : Y → A) (f : A → ℝ) :=
  avg fun y => (1-r y)*f (hist y)

lemma rej_bound (r : Y → ℝ) (hr : Safe r) (hist : Y → A) (f : A → ℝ) (hf : Safe f) :
    0 ≤ rej r hist f ∧ rej r hist f + avg r ≤ 1 := by
  constructor
  · exact avg_nonneg fun y => mul_nonneg (ud _ (hr y)).1 (hf _).1
  · unfold rej
    rw [← avg_add]
    refine (avg_mono (g:=fun _ => (1:ℝ)) ?_).trans (le_of_eq (avg_const _))
    intro y
    exact (add_le_add (mul_le_of_le_one_right (ud _ (hr y)).1 (hf _).2) le_rfl).trans
      (le_of_eq (sub_add_cancel _ _))

lemma avg_bound (r s : K → ℝ) (h : ∀ k, 0 ≤ r k ∧ r k + s k ≤ 1) :
    0 ≤ avg r ∧ avg r + avg s ≤ 1 := by
  rw [← avg_add]
  exact ⟨avg_nonneg (fun k => (h k).1),(avg_mono (fun k => (h k).2)).trans (le_of_eq (avg_const _))⟩

lemma splitPair {X Z : Type} [Fintype X] [Fintype Z] (r : X × Z → ℝ) :
    avg r = avg (fun u => avg (fun x => r (u,x))) :=
  avg_prod (fun u x => r (u,x))

set_option maxHeartbeats 700000 in
def double (hc : Fintype.card K = 2^128) (pre : Bool)
    (s : K → K → ℝ) (hs : ∀ t, Safe (s t)) (stop : K × K → A) :
    Layer K A (K × K) pre pre toll where
  pass w _ y := density s w y.1 y.2
  ref _ := mass s
  kill _ := rej (fun y => s y.1 y.2) stop
  valid _ _ _ := Sim.unit_avg _ (fun _ => hs _ _)
  validRef _ := Sim.unit_avg _ fun t => Sim.unit_avg _ (hs t)
  causal h := ⟨h,fun _ _ _ => rfl⟩
  massR w _ f hf := by
    have h := rej_bound (fun y : K × K => s y.1 y.2) (fun y => hs _ _) stop f hf
    rw [avg_prod s] at h
    rw [avg_prod (fun u x => density s w u x)]
    simp_rw [show ∀ u, avg (fun x => density s w u x) = mass s from density_total s w,avg_const]
    exact h
  massI f hf := by
    have h := rej_bound (fun y : K × K => s y.1 y.2) (fun y => hs _ _) stop f hf
    rw [avg_prod s] at h
    rw [avg_const,avg_const]
    exact h
  centeredKill _ _ _ := by rw [avg_const]
  score w h hh := by
    rw [avg_const,splitPair,splitPair]
    exact compress128 hc s hs w (fun u e => h (u,e)) (fun _ _ => hh _)
  independent _ _ _ _ := rfl

/- A second, independent scalar for either auxiliary domain. The
   continuation never receives this scalar. Its rejected path can vary. -/
def fresh {δ : ℝ} (pre : Bool) (L : Layer K A Y true false δ) :
    Layer K A Y pre pre δ where
  pass w _ y := avg fun t => L.pass w t y
  ref := L.ref
  kill _ f := avg fun t => L.kill t f
  valid w _ y := Sim.unit_avg _ fun t => L.valid w t y
  validRef := L.validRef
  causal h := ⟨h,fun _ _ _ => rfl⟩
  massR w _ f hf := by
    rw [avg_swap (fun y t => L.pass w t y)]
    exact avg_bound _ _ fun k => L.massR w k f hf
  massI f hf := by rw [avg_const]; exact L.massI f hf
  centeredKill _ _ _ := (avg_const _).symm
  score w h hh := by
    rw [avg_const]
    simp_rw [← avg_mul]
    rw [avg_swap (fun y t => L.pass w t y * h y)]
    exact L.score w h hh
  independent _ _ _ _ := rfl

variable [Fintype V] [AddCommGroup V] [Module K V] {B : Type} [Fintype B] [DecidableEq B]

def prior (wt : K → ℝ) (f : V → B) (d : V → B) (k : K) (p : V × V) :=
  wt k * one (f (p.2+k • p.1)) (d p.1)

omit [Fintype V] [Fintype K] [Fintype B] in
lemma priorSafe (wt : K → ℝ) (hw : Safe wt) (f : V → B) (d : V → B) (k : K) :
    Safe (prior wt f d k) := by
  intro y
  unfold prior one
  split
  · rw [mul_one]; exact hw k
  · rw [mul_zero]; exact ⟨le_rfl,zero_le_one⟩

omit [Fintype B] in
lemma priorMass (wt : K → ℝ) (f : V → B) (d : V → B) :
    avg (fun k => avg (prior wt f d k)) =
    avg (fun y : V × V => avg wt * prob f (d y.1)) := by
  rw [avg_swap (prior wt f d),splitPair,
      avg_prod (fun u (_ : V) => avg wt * prob f (d u))]
  change avg (fun u => avg (fun x => filterMass wt f d u x)) = _
  simp_rw [show ∀ u, avg (fun x => filterMass wt f d u x) = avg wt * prob f (d u)
    from filtered_total wt f d,avg_const]

def oldShift (hc : Fintype.card K = 2^128)
    (wt : K → ℝ) (hw : Safe wt) (f : V → B) (d : V → B)
    (stop : K → V × V → A) : Layer K A (V × V) true false toll where
  pass _ := prior wt f d
  ref y := avg wt * prob f (d y.1)
  kill k := rej (prior wt f d k) (stop k)
  valid _ k := priorSafe wt hw f d k
  validRef y := by
    dsimp only
    rw [← filtered_total wt f d y.1]
    exact Sim.unit_avg _ (fun x => Sim.unit_avg _ fun t => priorSafe wt hw f d t (y.1,x))
  causal h := by contradiction
  massR _ k f' hf := rej_bound _ (priorSafe wt hw f d k) (stop k) f' hf
  massI f' hf := by
    rw [← priorMass wt f d]
    exact avg_bound _ _ fun k => rej_bound _ (priorSafe wt hw f d k) (stop k) f' hf
  centeredKill h := by contradiction
  score _ h hh := by
    rw [avg_swap (fun k y => prior wt f d k y * h y)]
    simp_rw [avg_mul]
    rw [splitPair,splitPair]
    exact shift128 hc wt hw f d (fun u x => h (u,x)) (fun _ _ => hh _)
  independent h := by contradiction
end PSI.Cut39
