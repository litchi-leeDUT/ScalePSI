import Sampling39

/- The reference keeps a latent old key until we average at the root.
   Survival may depend on the old key. Rejections are evaluated on site. -/
noncomputable section
namespace PSI.Reduction41
open Cut39
open scoped Classical
variable {D K A Y : Type} [Field K] [Fintype K] [Fintype Y] [Nonempty Y]
  {ε δ : ℝ}

abbrev Family (D K A : Type) := K → Sem D K A

structure Sound (ε : ℝ) (g : Family D K A) : Prop where
  law : ∀ k, Measure A (g k).core 1
  gap : ∀ (d : D) (f : K → A → ℝ), (∀ w, Safe (f w)) →
    ∀ p : K → K → ℝ, (∀ w, Safe (p w)) →
    |avg (fun w => avg (fun k => p w k * ((g k).real d w k (f w) - (g k).core (f w))))| ≤ ε

theorem liftFixed (e : Sem D K A) (law : Measure A e.core 1) (h : Cut39.Valid false ε e) :
    Sound ε (fun _ => e) := by
  refine ⟨fun _ => law,fun d f hf p hp => h d f hf p ⟨?_,by simp⟩⟩
  exact fun w k => by rw [abs_of_nonneg (hp w k).1]; exact (hp w k).2

theorem done (a : A) : Sound 0 (fun _ : K => leaf (D:=D) (K:=K) a) :=
  liftFixed _ (.atom a) (leafValid false a)

def select (s : K → Bool) (halt : K → A) (n : Family D K A) : Family D K A :=
  fun k => if s k then n k else leaf (halt k)

omit [Field K] in
/-- No denominator, including an all-reject gate. The stopped transcript
is produced here, even if every later layer would abort as well. -/
theorem selectSound (s : K → Bool) (stop : K → A) (n : Family D K A) (h : Sound ε n) :
    Sound ε (select s stop n) := by
  constructor
  · intro k
    unfold select
    split
    · exact h.law k
    · exact .atom _
  · intro d f hf p hp
    let q := fun w k => if s k then p w k else 0
    have hq (w : K) : Safe (q w) := by
      intro k
      unfold q
      split
      · exact hp w k
      · exact ⟨le_rfl,zero_le_one⟩
    refine le_trans (le_of_eq (congrArg abs (avg_ext fun w => avg_ext fun k => ?_))) (h.gap d f hf q hq)
    cases e : s k <;> simp [select,e,q,leaf]

omit [Field K] in
theorem drawSound (π : D → K → K → Equiv.Perm Y) (n : Y → Family D K A)
    (h : ∀ y, Sound ε (n y)) :
    Sound ε (fun k => draw π (fun y => n y k)) := by
  constructor
  · intro k
    have H := Measure.mean (fun y => (n y k).core) (fun _ => 1) (fun y => (h y).law k)
    rw [avg_const] at H
    exact H
  · intro d f hf p hp
    have he (w k : K) : (draw π (fun y => n y k)).real d w k (f w) =
        avg (fun y => (n y k).real d w k (f w)) :=
      avg_equiv (π d w k) (fun y => (n y k).real d w k (f w))
    simp_rw [he,show ∀ w k, (draw π (fun y => n y k)).core (f w) =
      avg (fun y => (n y k).core (f w)) from fun _ _ => rfl,← avg_sub,← mul_avg]
    rw [avg3]
    exact (avg_abs_le _).trans ((avg_mono (fun y => (h y).gap d f hf p hp)).trans
      (le_of_eq (avg_const _)))

omit [Field K] in
theorem firstSound (bad : D → K → K → Prop)
    (cost : ∀ d, avg (fun w => avg (fun k => if bad d w k then (1:ℝ) else 0)) ≤ δ)
    (escape n : Family D K A) (h : Sound ε n) :
    Sound (δ+ε) (fun k => exceptional bad (escape k) (n k)) := by
  refine ⟨h.law,?_⟩
  intro d f hf p hp
  let r (w k : K) := p w k * ((exceptional bad (escape k) (n k)).real d w k (f w) -
    (n k).real d w k (f w))
  have u (w k : K) : |r w k| ≤ if bad d w k then (1:ℝ) else 0 := by
    have a := (escape k).realUnit d w k (f w) (hf w)
    have b := (n k).realUnit d w k (f w) (hf w)
    by_cases z : bad d w k
    · simp only [r,exceptional,if_pos z,abs_mul,abs_of_nonneg (hp w k).1]
      apply mul_le_one₀ (hp w k).2 (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [a.1,a.2,b.1,b.2]
    · simp [r,exceptional,z]
  have hr : |avg (fun w => avg (r w))| ≤ δ :=
    (avg_abs_le _).trans ((avg_mono (fun w => (avg_abs_le _).trans
      (avg_mono (u w)))).trans (cost d))
  have idn (w k : K) :
      p w k * ((exceptional bad (escape k) (n k)).real d w k (f w) -
        (exceptional bad (escape k) (n k)).core (f w)) =
      r w k + p w k * ((n k).real d w k (f w) - (n k).core (f w)) := by
    unfold r
    simp only [exceptional]
    ring
  simp_rw [idn,avg_add]
  exact (abs_add_le _ _).trans (add_le_add hr (h.gap d f hf p hp))

/-- Pair compression, a fresh auxiliary shift and B's projection all have
a local comparison pointwise in the old key. -/
theorem layerSound (L : Layer K A Y false false δ)
    (kill : Measure A (fun f => avg fun k => L.kill k f) (1-avg L.ref))
    (n : Y → Family D K A) (h : ∀ y, Sound ε (n y)) :
    Sound (δ+ε) (fun k => step L (fun y => n y k)) := by
  refine ⟨fun k => stepMeasure L _ (fun y => (h y).law k) kill,?_⟩
  intro d f hf p hp
  let R := fun w k y => p w k * L.pass w k y *
    ((n y k).real d w k (f w) - (n y k).core (f w))
  let J := fun w k => p w k * ((L.kill k (f w) +
    avg (fun y => L.pass w k y * (n y k).core (f w))) - (step L (fun y => n y k)).core (f w))
  have decomp (w k : K) :
      p w k * ((step L (fun y => n y k)).real d w k (f w) -
        (step L (fun y => n y k)).core (f w)) = J w k + avg (R w k) := by
    unfold J R
    simp only [mul_assoc,mul_sub,avg_sub,mul_avg,step]
    ring
  have hJ (w k : K) : |J w k| ≤ δ := by
    let r := fun y => (n y k).core (f w)
    have h0 := L.score w r (fun y => (n y k).coreUnit _ (hf w))
    have con (j : K) : L.pass w j = L.pass w k := by
      funext y
      exact (L.independent rfl w j y).trans (L.independent rfl w k y).symm
    have flat : avg (fun j => avg (fun y => L.pass w j y * r y)) =
        avg (fun y => L.pass w k y * r y) := by
      refine (avg_ext (g:=fun _ => avg (fun y => L.pass w k y * r y)) ?_).trans (avg_const _)
      intro j
      rw [con j]
    rw [flat] at h0
    unfold J
    simp only [step,L.centeredKill rfl k,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg (hp w k).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp w k).2).trans h0
  have hR (y : Y) : |avg (fun w => avg (fun k => R w k y))| ≤ ε := by
    apply (h y).gap d f hf (fun w k => p w k * L.pass w k y)
    exact fun w k => ⟨mul_nonneg (hp w k).1 (L.valid w k y).1,
      mul_le_one₀ (hp w k).2 (L.valid w k y).1 (L.valid w k y).2⟩
  simp_rw [decomp,avg_add]
  rw [avg3 R]
  have hj (w : K) : |avg (J w)| ≤ δ :=
    (avg_abs_le _).trans ((avg_mono (hJ w)).trans (le_of_eq (avg_const _)))
  exact (abs_add_le _ _).trans (add_le_add
    ((avg_abs_le _).trans ((avg_mono hj).trans (le_of_eq (avg_const _))))
    ((avg_abs_le _).trans ((avg_mono hR).trans (le_of_eq (avg_const _)))))

end PSI.Reduction41
