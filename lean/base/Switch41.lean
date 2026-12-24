import Emission41

noncomputable section
namespace PSI.Issue41.AuditRows
open Finset Collide37
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512
variable {m : ℕ} (a : AuditRows m)

abbrev Score (m : ℕ) := Seed m 80 → DSeed → Key → (Fin 128 → Fin m → Bit) → ℝ

def forward (s : Score m) (z : Seed m 80) (d : DSeed) :=
  ∑ x ∈ a.choicesOn z, s z d (compress d x) (a.actual d x)

def reference (s : Score m) (z : Seed m 80) (d : DSeed) :=
  ((a.choicesOn z).card : ℝ) * avg (fun k => s z d k (a.material z d k))

def price (z : Seed m 80) :=
    (if heterogeneous a.delta (a.free z) then (a.choicesOn z).card else 0) * 2^335 +
        (a.choicesOn z).card * (Toe37.badSeeds Bit 128 (a.free z)).card

-- Only the binder-name style pass exceeds its fixed budget on the 208-row term.
set_option linter.constructorNameAsVariable false in
lemma perChallenge (s : Score m) (safe : ∀ z d k t, 0 ≤ s z d k t ∧ s z d k t ≤ 1)
    (z : Seed m 80) :
    |∑ d, (a.forward s z d - a.reference s z d)| ≤ (a.price z : ℝ) := by
  let b := Toe37.badSeeds Bit 128 (a.free z)
  let c := (a.choicesOn z).card
  let r := if heterogeneous a.delta (a.free z) then c else 0
  have each (d : DSeed) : |a.forward s z d - a.reference s z d| ≤
      (r : ℝ) + (if d ∈ b then (c : ℝ) else 0) := by
    have basic : |a.forward s z d - a.reference s z d| ≤ (c : ℝ) := by
      have l : 0 ≤ a.forward s z d := sum_nonneg (fun _ _ => (safe _ _ _ _).1)
      have u : a.forward s z d ≤ (c : ℝ) := by
        simpa [forward,c] using
          (sum_le_sum (s:=a.choicesOn z) (f:=fun x => s z d (compress d x) (a.actual d x))
            (g:=fun _ => (1:ℝ)) (fun x _ => (safe _ _ _ _).2))
      have l' : 0 ≤ a.reference s z d :=
        mul_nonneg (by positivity) (avg_nonneg (fun _ => (safe _ _ _ _).1))
      have u' : a.reference s z d ≤ (c : ℝ) := by
        have h : avg (fun k => s z d k (a.material z d k)) ≤ 1 :=
          (avg_mono (g:=fun _ => 1) (fun _ => (safe _ _ _ _).2)).trans_eq (avg_const _)
        exact mul_le_of_le_one_right (by positivity) h
      rw [abs_le]
      constructor <;> linarith
    by_cases he : heterogeneous a.delta (a.free z)
    · simpa [r,he] using (basic.trans (le_add_of_nonneg_right
        (show 0 ≤ if d ∈ b then (c : ℝ) else 0 by split <;> positivity)))
    by_cases hd : d ∈ b
    · simpa [r,he,hd] using basic
    · have eq : a.forward s z d = a.reference s z d := a.emit z he d hd (s z d)
      simp [eq,r,he,hd]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun d _ => each d)).trans
  have nc : Fintype.card DSeed = 2^335 := by
    simp only [DSeed,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,nc]
  change _ ≤ ((r * 2^335 + c*b.card : ℕ) : ℝ)
  push_cast
  exact le_of_eq (by ring)

/-- Arbitrary retained failures are common mass. G-dependent answers
and any joint downstream test of the body and key are admitted. -/
theorem switch (s : Score m) (safe : ∀ z d k t, 0 ≤ s z d k t ∧ s z d k t ≤ 1)
    (refusals : ℝ) :
    let n : ℝ := 2^208 * (Fintype.card (Seed m 80) : ℝ) * 2^335
    |(refusals + (∑ z, ∑ d, a.forward s z d)/n) -
      (refusals + (∑ z, ∑ d, a.reference s z d)/n)| ≤ 4/(2:ℝ)^80 := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  rw [add_sub_add_left_eq_sub,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hn]
  simp_rw [← sum_sub_distrib]
  have h : |∑ z, ∑ d, (a.forward s z d - a.reference s z d)| ≤
      ((∑ z, a.price z : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => a.perChallenge s safe z))
  apply (div_le_div_of_nonneg_right h hn.le).trans
  rw [div_le_div_iff₀ hn (by positivity)]
  rw [mul_comm _ ((2:ℝ)^80)]
  have raw : 2^80 * (∑ z, a.price z) ≤ 4 * 2^208 * Fintype.card (Seed m 80) * 2^335 :=
    a.acceptedBad
  unfold n
  rw [← mul_assoc,← mul_assoc]
  exact_mod_cast raw

end PSI.Issue41.AuditRows
