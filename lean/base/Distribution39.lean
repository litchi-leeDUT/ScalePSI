import Full39
noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {A K D Y S Q R P : Type} [Field K] [Fintype K] [Fintype Y] [Nonempty Y]

/-- Finite nonnegative sums, with an explicit mass. In particular this
prevents treating an arbitrary nonlinear test evaluator as a distribution. -/
inductive Measure (A : Type) : ((A → ℝ) → ℝ) → ℝ → Prop where
  | atom (x : A) : Measure A (fun f => f x) 1
  | scale {m e} (r : ℝ) (hr : 0 ≤ r) : Measure A e m →
      Measure A (fun f => r * e f) (r*m)
  | add {m n e g} : Measure A e m → Measure A g n →
      Measure A (fun f => e f + g f) (m+n)
  | mean {X : Type} [Fintype X] [Nonempty X] (e : X → (A → ℝ) → ℝ)
      (m : X → ℝ) : (∀ x, Measure A (e x) (m x)) →
      Measure A (fun f => avg (fun x => e x f)) (avg m)

theorem measureConst {e : (A → ℝ) → ℝ} {m : ℝ} (h : Measure A e m) (c : ℝ) :
    e (fun _ => c) = m*c := by
  induction h with
  | atom => simp
  | scale _ _ _ ih => simp only [ih,mul_assoc]
  | add _ _ ihu ihv => simp only [ihu,ihv,add_mul]
  | mean _ _ _ ih => simp_rw [ih,avg_mul]

theorem measureGap {e : (A → ℝ) → ℝ} {m : ℝ} (h : Measure A e m)
    (f g : A → ℝ) (b : ℝ) (hb : ∀ x, |f x-g x| ≤ b) :
    |e f - e g| ≤ m*b := by
  induction h with
  | atom x => simpa using hb x
  | scale r hr _ ih =>
    rw [← mul_sub,abs_mul,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr
  | add _ _ ih jh =>
    rw [add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih jh)
  | mean _ _ _ ih =>
    rw [← avg_sub,← avg_mul]
    exact (avg_abs_le _).trans (avg_mono ih)

lemma measureRej (r : Y → ℝ) (hr : Safe r) (stop : Y → A) :
    Measure A (rej r stop) (1-avg r) := by
  have mr := Measure.mean (A:=A) (fun y f => (1-r y)*f (stop y))
    (fun y => (1-r y)*1) (fun y => .scale _ (ud _ (hr y)).1 (.atom _))
  simp only [mul_one,avg_sub,avg_const] at mr
  exact mr

lemma stepMeasure {a b : Bool} {δ : ℝ} (L : Layer K A Y a b δ)
    (n : Y → Sem D K A) (hn : ∀ y, Measure A (n y).core 1)
    (h : Measure A (fun f => avg fun k => L.kill k f) (1-avg L.ref)) :
    Measure A (step L n).core 1 := by
  have m := Measure.mean (A:=A) (fun y f => L.ref y * (n y).core f)
    (fun y => L.ref y * 1) (fun y => .scale _ (L.validRef y).1 (hn y))
  simp only [mul_one] at m
  have t := Measure.add h m
  rw [sub_add_cancel] at t
  exact t

variable {V B : Type} [Fintype V] [AddCommGroup V] [Module K V] [Fintype B] [DecidableEq B]

lemma oldRej (hc : Fintype.card K = 2^128) (wt : K → ℝ) (hw : Safe wt) (f d : V → B)
    (stop : K → V × V → A) :
    let L := oldShift hc wt hw f d stop
    Measure A (fun h => avg fun k => L.kill k h) (1 - avg L.ref) := by
  have H := Measure.mean (A:=A) (fun k => rej (prior wt f d k) (stop k))
    (fun k => 1 - avg (prior wt f d k))
    (fun k => measureRej _ (priorSafe wt hw f d k) _)
  rw [avg_sub,avg_const,priorMass] at H
  exact H

theorem probability {a : Bool} {ε : ℝ} {hc : Fintype.card K = 2^128}
    {e : G D K S P Q R} (der : Derives hc a ε e) : Measure _ e.core 1 := by
  induction der with
  | finish _ x => exact .atom x
  | weaken _ _ ih => exact ih
  | mask π n _ ih =>
    have h := Measure.mean (fun x => (n x).core) (fun _ => 1) ih
    rw [avg_const] at h
    exact h
  | first _ _ _ _ _ _ _ _ ih => exact ih
  | pair s hs stop n _ ih =>
    apply stepMeasure _ n ih
    simp only [double,avg_const]
    unfold mass
    rw [← avg_prod s]
    exact measureRej (fun y : K × K => s y.1 y.2) (fun _ => hs _ _) _
  | auxiliary wt hw f d stop n _ ih =>
    apply stepMeasure _ n ih
    simp only [fresh,avg_const]
    exact oldRej hc wt hw f d (fun t => aborted ∘ stop t)
  | mainA wt hw f d stop n _ ih =>
    exact stepMeasure _ _ ih (oldRej hc wt hw f d (fun t => aborted ∘ stop t))
  | mainB L _ _ _ _ F d _ _ stop n _ ih =>
    apply stepMeasure _ n ih
    simp only [bob,avg_const,totalReduced]
    exact measureRej _ (ticket_safe L F d) _

theorem commonProbability {I L : Type} [AddCommGroup L] (hc : Fintype.card K = 2^128)
    (b : Backend D K I L S Q R) (side : Shift K S Q R ⊕ Project K S Q R) (s : S) :
    Measure _ (full hc b side s).core 1 :=
  probability (completeDerivation hc b side s)
end PSI.Cut39
