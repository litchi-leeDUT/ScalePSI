import Kernel

/-! Column-by-column construction. Independent uniform product sampling is
encoded by product types. A direction may be reused on both sides. -/
noncomputable section
namespace PSI
open scoped Classical
variable {K V A T W D : Type} [Field K] [Fintype K]
  [AddCommGroup V] [Fintype V] [Module K V]
  [AddCommGroup A] [Fintype A] [AddCommGroup T] [Fintype T]
  [AddCommGroup W] [Fintype W] [Fintype D] [Nonempty D]

structure Valid (P : D → A →+ W) (g : D → T →+ A) (δ ε : ℝ) : Prop where
  onto : ∀ d, Function.Surjective (P d)
  hide : ∀ d t, P d (g d t) = 0
  mix : Mix (fun z : D × T => g z.1 z.2) δ
  coll : ∀ y, y ≠ 0 → avg (fun u => one (P u y) 0) ≤ ε

def compress (u : V) : (V × K) →+ V where
  toFun x := x.1 - x.2 • u
  map_zero' := by simp
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel

def injectLine (u : V) : K →+ V × K where
  toFun t := (t • u,t)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_smul]

omit [Fintype K] in
lemma single_coll (y : V × K) (hy : y ≠ 0) :
    avg (fun u => one (compress u y) 0) ≤ 1 / (Fintype.card V : ℝ) := by
  rw [← avg_same (y.2⁻¹ • y.1) (1:ℝ)]
  apply avg_mono
  intro u
  by_cases h : compress u y = 0
  · have e : y.1 = y.2 • u := sub_eq_zero.mp h
    have hn : y.2 ≠ 0 := by
      intro hz
      apply hy
      exact Prod.ext (by simpa [hz] using e) hz
    have eq : y.2⁻¹ • y.1 = u := by rw [e,inv_smul_smul₀ hn]
    simp [one,h,eq]
  · rw [show one (compress u y) 0 = 0 from if_neg h]
    split <;> norm_num

lemma join_mix (g : D → T →+ A) (hg : Mix (fun w : D × T => g w.1 w.2)
    (1 / (Fintype.card K : ℝ))) :
    Mix (fun w : (V × D) × (K × T) => (injectLine w.1.1 w.2.1,g w.1.2 w.2.2))
    (1 / (Fintype.card K : ℝ)) := by
  let e : (V × D) × (K × T) ≃ (V × K) × (D × T) :=
    ⟨fun w => ((w.1.1,w.2.1),(w.1.2,w.2.2)),
     fun w => ((w.1.1,w.2.1),(w.1.2,w.2.2)),fun _ => rfl,fun _ => rfl⟩
  intro B hb
  refine le_trans (le_of_eq (avg_equiv e (fun w => hit B (spare w.1,g w.2.1 w.2.2)))) ?_
  exact mix_cons _ hg _ hb

def appendP (P : D → A →+ W) (u : V × D) :=
  (compress (K:=K) u.1).prodMap (P u.2)

def appendG (g : D → T →+ A) (u : V × D) :=
  (injectLine (K:=K) u.1).prodMap (g u.2)

omit [Fintype W] in
theorem valid_cons (P : D → A →+ W) (g : D → T →+ A) (ε : ℝ)
    (h : Valid P g (1 / (Fintype.card K : ℝ)) ε)
    (sz : 1 / (Fintype.card V : ℝ) ≤ ε) :
    Valid (appendP (K:=K) (V:=V) P) (appendG g) (1 / (Fintype.card K : ℝ)) ε := by
  constructor
  · intro u y
    obtain ⟨a,ha⟩ := h.onto u.2 y.2
    exact ⟨((y.1,0),a),Prod.ext (by change y.1 - (0:K) • u.1 = y.1; simp) ha⟩
  · intro u t
    exact Prod.ext (sub_self (t.1 • u.1)) (h.hide u.2 t.2)
  · exact join_mix g h.mix
  · intro y hy
    have he (u : V × D) (heq : appendP (K:=K) P u y = 0) :
        compress u.1 y.1 = 0 ∧ P u.2 y.2 = 0 :=
      ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
    by_cases ht : y.2 = 0
    · have hn : y.1 ≠ 0 := fun h0 => hy (Prod.ext h0 ht)
      have hh : avg (fun u : V × D => one (compress u.1 y.1) 0) ≤ ε := by
        rw [avg_prod (fun u (_ : D) => one (compress u y.1) 0)]
        simp only [avg_const]
        exact (single_coll _ hn).trans sz
      refine le_trans (avg_mono ?_) hh
      intro u
      by_cases hz : appendP (K:=K) P u y = 0
      · simp [one,hz,(he u hz).1]
      · simp only [one,if_neg hz]; split <;> norm_num
    · have hh : avg (fun u : V × D => one (P u.2 y.2) 0) ≤ ε := by
        rw [avg_prod (fun (_ : V) d => one (P d y.2) 0),avg_const]
        exact h.coll _ ht
      refine le_trans (avg_mono ?_) hh
      intro u
      by_cases hz : appendP (K:=K) P u y = 0
      · simp [one,hz,(he u hz).2]
      · simp only [one,if_neg hz]; split <;> norm_num

lemma empty_valid [Subsingleton A] (δ ε : ℝ) :
    Valid (fun _ : D => AddMonoidHom.id A) (fun _ : D => (0 : T →+ A)) δ ε := by
  constructor
  · intro d a; exact ⟨a,rfl⟩
  · intro d t; rfl
  · intro P h
    have hu (x : A) : hit P x = 1 := if_pos (by rw [Subsingleton.elim x 0]; exact h.1)
    have he : density P = 1 := (avg_ext hu).trans (avg_const _)
    simp [he,hu]
  · intro y hy; exact False.elim (hy (Subsingleton.elim _ _))

omit [Fintype D] [Nonempty D] in
lemma onto_uniform (P : A →+ W) (hp : Function.Surjective P) (z : W → ℝ) :
    avg (fun a => z (P a)) = avg z := by
  have aux (w : W) : avg (fun a => z (P a + w)) = avg (fun a => z (P a)) := by
    obtain ⟨b,rfl⟩ := hp w
    simp_rw [← map_add]
    exact shift_mean (fun a => z (P a)) _
  have aux' (a : A) : avg (fun w => z (P a + w)) = avg z := by
    simp_rw [add_comm (P a)]
    exact shift_mean z _
  have h := avg_swap (fun a w => z (P a + w))
  simp only [aux,aux',avg_const] at h
  exact h.symm

theorem bob_games (P : D → A →+ W) (g : D → T →+ A) {δ ε : ℝ}
    (valid : Valid P g δ ε) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (f : A →+ A) (d : D → W) (z : D → W → ℝ)
    (hz : ∀ u w, z u w ∈ Set.Icc (0:ℝ) 1) :
    |avg (fun u => avg (fun x => one (P u (f x)) (d u) * z u (P u x))) -
      avg (fun u => prob (fun x => P u (f x)) (d u) * avg (z u))| ≤ δ/2 + ε := by
  have h := projected_test f P g δ ε hd he valid.mix valid.coll d
    (fun u x => z u (P u x)) (fun u x => hz _ _)
    (fun u x t => by simp [valid.hide])
  unfold cov at h
  simp_rw [fun u => onto_uniform (P u) (valid.onto u) (z u)] at h
  rw [avg_sub] at h
  exact h

lemma column_size (h : ℕ) (hh : 65 ≤ h) :
    1 / (Fintype.card (Fin h → K) : ℝ) ≤ 1 / (Fintype.card K : ℝ)^65 := by
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) hh)
end PSI
