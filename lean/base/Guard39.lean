import Tree39
import RawPorts
import End38

noncomputable section
namespace PSI.Cut39
open Polynomial
open scoped Classical
variable {K D A B : Type} [Field K] [Fintype K]

/- Arbitrary behaviour beyond the first discrepant test, even if the
   adversary later elects to open or to issue further oracle queries. -/
def exceptional (bad : D → K → K → Prop) (escaped checked : Sem D K A) : Sem D K A where
  real d w k f := if bad d w k then escaped.real d w k f else checked.real d w k f
  core := checked.core
  realUnit d w k f hf := by split <;> exact Sem.realUnit _ _ _ _ _ hf
  coreUnit := checked.coreUnit

lemma exceptionalValid {a : Bool} {ε δ : ℝ} (bad : D → K → K → Prop)
    (cost : ∀ d, avg (fun w => avg (fun k => if bad d w k then (1:ℝ) else 0)) ≤ δ)
    (escaped checked : Sem D K A) (hc : Valid a ε checked) :
    Valid a (δ+ε) (exceptional bad escaped checked) := by
  intro d f hf p hp
  let r (w k : K) := p w k * ((exceptional bad escaped checked).real d w k (f w) -
    checked.real d w k (f w))
  have h (w k : K) : |r w k| ≤ if bad d w k then (1:ℝ) else 0 := by
    have u := escaped.realUnit d w k (f w) (hf w)
    have v := checked.realUnit d w k (f w) (hf w)
    by_cases h : bad d w k
    · simp only [r,exceptional,if_pos h,abs_mul]
      apply mul_le_one₀ (hp.1 w k) (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [u.1,u.2,v.1,v.2]
    · simp [r,exceptional,h]
  have hr : |avg (fun w => avg (r w))| ≤ δ :=
    (avg_abs_le _).trans ((avg_mono (fun w => (avg_abs_le _).trans
      (avg_mono (h w)))).trans (cost d))
  have split (w k : K) :
      p w k * ((exceptional bad escaped checked).real d w k (f w) -
        (exceptional bad escaped checked).core (f w)) =
      r w k + p w k * (checked.real d w k (f w) - checked.core (f w)) := by
    unfold r
    simp only [exceptional]
    ring
  simp_rw [split,avg_add]
  exact (abs_add_le _ _).trans (add_le_add hr (hc d f hf p hp))

def root (out : Bool) (P : D → K[X]) (d : D) (w k : K) :=
  (P d).eval (if out then w else k) = 0

theorem guardValid {a : Bool} {ε : ℝ} (out : Bool) (P : D → K[X]) (n : ℕ)
    (hn : ∀ d, P d ≠ 0) (hd : ∀ d, (P d).natDegree ≤ n)
    (escaped checked : Sem D K A) (hc : Valid a ε checked) :
    Valid a (n / (Fintype.card K : ℝ)+ε) (exceptional (root out P) escaped checked) := by
  apply exceptionalValid _ _ _ _ hc
  intro d
  have h : avg (fun x : K => one ((P d).eval x) 0) ≤ n / (Fintype.card K : ℝ) :=
    (roots_test id Function.injective_id (P d) (hn d)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hd d)) (by positivity))
  cases out <;> simp [root,one] at * <;> exact h

/- Explicit semantic cut: private output metadata exists only on the live constructor. -/
inductive Bare (S P : Type) where
  | halt (trace : S)
  | ready (record : P)

def disclose {S P : Type} (w : K) : Bare S P → ScalePSI38.Cut S P K
  | .halt s => .stopped s
  | .ready x => .live x w

omit [Field K] [Fintype K] in
lemma noKey {S P : Type} (s : S) (w w' : K) :
    disclose (P:=P) w (.halt s) = disclose w' (.halt s) := rfl

def scoreReal (g : Sem D K A) (d : D) (f : K → A → ℝ) :=
  avg (fun w => avg (fun k => g.real d w k (f w)))
def scoreCore (g : Sem D K A) (f : K → A → ℝ) :=
  avg fun w => g.core (f w)

theorem cut {a : Bool} {ε : ℝ} (g : Sem D K A) (h : Valid a ε g)
    (d : D) (f : K → A → ℝ) (hf : ∀ w, Safe (f w)) :
    |scoreReal g d f - scoreCore g f| ≤ ε := by
  have z := h d f hf (fun _ _ => 1) ⟨fun _ _ => by simp,fun _ _ _ => rfl⟩
  simpa only [one_mul,avg_sub,avg_const,scoreReal,scoreCore] using z

/- Coupling to an independent key on the live branch. The same core is
   used twice, and there is no lower bound on the probability of reaching it. -/
theorem dummy {a : Bool} {ε : ℝ} {S P : Type}
    (g : Sem D K (Bare S P)) (hg : Valid a ε g) (d d' : D)
    (f : ScalePSI38.Cut S P K → ℝ) (hf : Safe f) :
    |scoreReal g d (fun w x => f (disclose w x)) -
       avg (fun v => scoreReal g d' (fun _ x => f (disclose v x)))| ≤ 2 * ε := by
  let r (v : K) (x : Bare S P) := f (disclose v x)
  have h₁ := cut g hg d r (fun _ _ => hf _)
  have h₂ := Sim.avg_gap (fun v => scoreReal g d' (fun _ => r v))
    (fun v => scoreCore g (fun _ => r v)) ε (fun v => cut g hg d' _ (fun _ _ => hf _))
  have hcore : avg (fun v => scoreCore g (fun _ => r v)) = scoreCore g r := by
    simp [scoreCore]
  rw [hcore,abs_sub_comm] at h₂
  rw [two_mul]
  exact (abs_sub_le _ (scoreCore g r) _).trans (add_le_add h₁ h₂)

/- Query trees can see only returned values, not the underlying private oracle. -/
def post {Q R S P : Type} (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ)
    (w : K) (v : Bare S P × (Q → R)) :=
  Sim.evaluate v.2 (run (disclose w v.1))

theorem postCut {Q R S P : Type} {a : Bool} {ε : ℝ}
    (g : Sem D K (Bare S P × (Q → R))) (hg : Valid a ε g)
    (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ)
    (h : ∀ x table, UnitScore (Sim.evaluate table (run x))) (d : D) :
    |scoreReal g d (post run) - scoreCore g (post run)| ≤ ε :=
  cut g hg d _ fun _ _ => h _ _

omit [Field K] [Fintype K] in
theorem postReplay {Q R S P : Type} (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ)
    (w : K) (v : Bare S P) (t t' : Q → R)
    (agree : ∀ q ∈ Sim.logOf t (run (disclose w v)), t' q = t q) :
    post run w (v,t') = post run w (v,t) ∧
    Sim.logOf t' (run (disclose w v)) = Sim.logOf t (run (disclose w v)) :=
  Sim.replay _ _ _ agree
end PSI.Cut39
